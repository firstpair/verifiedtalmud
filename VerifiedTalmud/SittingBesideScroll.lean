import VerifiedTalmud.Catalog
/-! 32b:6–7. The first flag selects the permissive view. Rav Huna moved the scroll onto an overturned jar before sitting. Rabba bar bar Ḥana reports the permissive ruling in Rabbi Yoḥanan’s name. The views part only when a scroll lies on the bed. -/
namespace Talmud.SittingBesideScroll
open Catalog

def paragraph6 : List String := ["אמר", "רב", "חלבו", "אנא", "חזיתיה", "לרב", "הונא", "דהוה", "יתיב", "אפוריא", "דס\"ת", "עליה", "וכף", "לכדא", "אארעא", "ואנח", "עליה", "ס\"ת", "והדר", "יתיב", "במיטה", "קסבר", "אסור", "לישב", "על", "גבי", "מיטה", "שס\"ת", "מונח", "עליה"]
def paragraph7 : List String := ["ופליגא", "דרבה", "בר", "בר", "חנה", "דאמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "מותר", "לישב", "על", "גבי", "מיטה", "שספר", "תורה", "מונח", "עליה", "ואם", "לחשך", "אדם", "לומר", "מעשה", "בר'", "אלעזר", "שהיה", "יושב", "על", "המיטה", "ונזכר", "שס\"ת", "מונח", "עליה", "ונשמט", "וישב", "ע\"ג", "קרקע", "ודומה", "כמי", "שהכישו", "נחש", "התם", "ס\"ת", "על", "גבי", "קרקע", "הוה"]

def words : List String := paragraph6 ++ paragraph7
abbrev maySit (permissive scrollOnBed : Bool) := permissive || !scrollOnBed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((words.drop 2).take 1 = ["חלבו"]) else
  if p = «rav-huna» then decide ((words.drop 5).take 2 = ["לרב", "הונא"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 31).take 4 = ["דרבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 41).take 1 = ["יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-helbo» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 5 = ["וכף", "לכדא", "אארעא", "ואנח", "עליה"]) ∧
    (maySit false s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b s : Bool) :
    (inPassage «rabbi-helbo» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 42).take 9 = ["מותר", "לישב", "על", "גבי", "מיטה", "שספר", "תורה", "מונח", "עליה"]) ∧
    (maySit a s ≠ maySit b s ↔ a ≠ b ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases s <;> decide

end Talmud.SittingBesideScroll
