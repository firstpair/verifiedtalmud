import VerifiedTalmud.Catalog
/-! 62b:10–12. A true flag marks renunciation of ownership. A true value means that he may drink wine. Rabbi Meir, who forbids, is abbreviated in the text and not modeled. -/
namespace Talmud.RenouncedSlaveDrinks
open Catalog

def paragraph10 : List String := ["מתני׳", "עבר", "מכנגד", "פניו", "ר\"מ", "אומר", "לא", "ישתה", "ורבי", "יוסי", "אומר", "ישתה:"]
def paragraph11 : List String := ["גמ׳", "לימא", "בדשמואל", "קמיפלגי", "דאמר", "שמואל", "המפקיר", "עבדו", "יצא", "לחירות", "וא\"צ", "גט", "שיחרור"]
def paragraph12 : List String := ["ר\"מ", "אית", "ליה", "דשמואל", "רבי", "יוסי", "לית", "ליה", "דשמואל"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev needsDeed (renounced : Bool) := !renounced
abbrev ruling (p : Person) : Option Bool := if p = «rabbi-yose-b-chalafta» then some true else none

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 2 = ["דאמר", "שמואל"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 8).take 3 = ["ורבי", "יוסי", "אומר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 4 = ["המפקיר", "עבדו", "יצא", "לחירות"]) ∧
    (needsDeed r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 4 = ["ורבי", "יוסי", "אומר", "ישתה:"]) ∧
    (ruling «rabbi-yose-b-chalafta» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RenouncedSlaveDrinks
