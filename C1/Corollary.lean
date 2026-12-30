import Statement
import PaddedLimit

namespace First
open Filter Topology

/-- For either rational or real padding, the joint large-length and
large-interval limit is exactly the first covering constant. -/
theorem joint (rationalOnly : Bool) :
    Tendsto (fun x : ℕ × ℕ => Padded.rate rationalOnly x.1 x.2)
      (atTop ×ˢ atTop) (𝓝 (sInf Source.values)) := by
  rw [Source.all_values]
  exact Padded.joint_of_interval rationalOnly attained.2

end First
