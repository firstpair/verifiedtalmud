import VerifiedTalmud.Catalog
/-! 92b:3. Compare the two songs attributed to those raised by Ezekiel. Match words literally, retaining their order. The wider debate over fact and parable is independent. -/
namespace Talmud.SongAccounts
open Catalog

def one : List String := ["ה'", "ממית", "בצדק", "ומחיה", "ברחמים"]
def two : List String := ["ה'", "ממית", "ומחיה", "מוריד", "שאול", "ויעל"]

def song (p : Person) := if p = «rabbi-eliezer-b-hyrcanus» then one else two
theorem different : song «rabbi-eliezer-b-hyrcanus» ≠ song «rabbi-yehoshua-b-hananyah» ∧ (song «rabbi-eliezer-b-hyrcanus»).length + 1 = (song «rabbi-yehoshua-b-hananyah»).length := by decide
theorem opening : (song «rabbi-eliezer-b-hyrcanus»).take 2 = (song «rabbi-yehoshua-b-hananyah»).take 2 ∧
    (song «rabbi-eliezer-b-hyrcanus»).take 3 ≠ (song «rabbi-yehoshua-b-hananyah»).take 3 := by decide
theorem repeated : (song «rabbi-eliezer-b-hyrcanus»).filter (fun w => (song «rabbi-yehoshua-b-hananyah»).contains w) =
    (song «rabbi-yehoshua-b-hananyah»).take 3 ∧ (song «rabbi-yehoshua-b-hananyah»).filter (fun w => (song «rabbi-eliezer-b-hyrcanus»).contains w) =
    (song «rabbi-yehoshua-b-hananyah»).take 3 := by decide

end Talmud.SongAccounts
