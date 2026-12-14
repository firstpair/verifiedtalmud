import VerifiedTalmud.Catalog
/-! 114b:26–27. Each lets one person give up his own lesser property to save another’s and be repaid from what was saved. They are tied to Joshua’s apportioning of the land. Values are in one unit and the branch is worth no more than the swarm. -/
namespace Talmud.CourtStipulationsOfRescue
open Catalog

def paragraph26 : List String := ["אבל", "לא", "יקוץ", "את", "סוכו", "[וכו']:", "תניא", "ר'", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה", "אומר", "תנאי", "ב\"ד", "הוא", "שיהא", "יורד", "לתוך", "שדה", "של", "חבירו", "וקוצץ", "סוכו", "של", "חבירו", "להציל", "את", "נחילו", "ונוטל", "דמי", "סוכו", "מתוך", "נחילו", "של", "חבירו"]
def paragraph27 : List String := ["ותנאי", "ב\"ד", "הוא", "שיהא", "שופך", "יינו", "ומציל", "את", "דובשנו", "של", "חבירו", "ונוטל", "דמי", "יינו", "מתוך", "דובשנו", "של", "חבירו", "ותנאי", "ב\"ד", "הוא", "שיהא", "מפרק", "את", "עציו", "וטוען", "פשתנו", "של", "חבירו", "ונוטל", "דמי", "עציו", "מתוך", "פשתנו", "של", "חבירו", "שע\"מ", "כן", "הנחיל", "יהושע", "לישראל", "את", "הארץ:"]

def words : List String := paragraph26 ++ paragraph27
abbrev stipulations : List String := ["branch for swarm", "wine for honey", "wood for flax"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 8).take 7 = ["ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה"]) else
  if p = «joshua» then decide ((words.drop 78).take 1 = ["יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 39).take 11 = ["ותנאי", "ב\"ד", "הוא", "שיהא", "שופך", "יינו", "ומציל", "את", "דובשנו", "של", "חבירו"]) ∧
    (stipulations.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (branch swarm kept : Nat) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 32).take 7 = ["ונוטל", "דמי", "סוכו", "מתוך", "נחילו", "של", "חבירו"]) ∧
    (branch ≤ swarm → kept = swarm - branch → kept + branch = swarm) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CourtStipulationsOfRescue
