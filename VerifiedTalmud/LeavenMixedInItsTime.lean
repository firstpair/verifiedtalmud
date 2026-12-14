import VerifiedTalmud.Catalog
/-! 29b:13–14. The first flag marks the time of the prohibition, the second that the leaven gives flavor. After its time the mixture is permitted, following Rabbi Shimon. For every prohibition the test is flavor, whether the mixture is of one kind or two. -/
namespace Talmud.LeavenMixedInItsTime
open Catalog

def paragraph13 : List String := ["ורבי", "יוחנן", "אמר", "חמץ", "בזמנו", "בין", "במינו", "ובין", "שלא", "במינו", "אסור", "בנותן", "טעם", "שלא", "בזמנו", "בין", "במינן", "בין", "שלא", "במינן", "מותר"]
def paragraph14 : List String := ["חמץ", "בזמנו", "בין", "במינו", "בין", "שלא", "במינו", "בנותן", "טעם", "ר'", "יוחנן", "לטעמיה", "דר'", "יוחנן", "וריש", "לקיש", "דאמרי", "תרוייהו", "כל", "איסורין", "שבתורה", "בין", "במינן", "בין", "שלא", "במינן", "בנותן", "טעם", "שלא", "בזמנו", "בין", "במינו", "בין", "שלא", "במינו", "מותרין", "כר'", "שמעון"]

def words : List String := paragraph13 ++ paragraph14
abbrev forbidden (inTime givesTaste : Bool) := inTime && givesTaste
abbrev prohibitedMixture (_sameKind givesTaste : Bool) := givesTaste

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 4 = ["ורבי", "יוחנן", "אמר", "חמץ"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 35).take 3 = ["וריש", "לקיש", "דאמרי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 57).take 2 = ["כר'", "שמעון"]) else
  false

theorem textualCase (t g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 10 = ["חמץ", "בזמנו", "בין", "במינו", "ובין", "שלא", "במינו", "אסור", "בנותן", "טעם"]) ∧
    (forbidden t g = true ↔ (t = true ∧ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases g <;> decide

theorem consequence (k g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 39).take 10 = ["כל", "איסורין", "שבתורה", "בין", "במינן", "בין", "שלא", "במינן", "בנותן", "טעם"]) ∧
    (prohibitedMixture true g = prohibitedMixture false g ∧ (prohibitedMixture k g = true ↔ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases g <;> decide

end Talmud.LeavenMixedInItsTime
