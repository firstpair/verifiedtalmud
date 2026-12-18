import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 36b:14–15. Rabbi Yoḥanan in the name of Rabbi Meir. Withstanding the trial (the flag), by the might of Jacob; from there he became a shepherd of Israel, “who leads Joseph like a flock”. -/
namespace Talmud.JosephOnTheStonesOfTheEphod
open Catalog

def paragraph14 : List String := ["מיד", "(בראשית", "מט,", "כד)", "ותשב", "באיתן", "קשתו", "א\"ר", "יוחנן", "משום", "ר'", "מאיר", "ששבה", "קשתו", "לאיתנו", "ויפוזו", "זרועי", "ידיו", "נעץ", "ידיו", "בקרקע", "ויצאה", "שכבת", "זרעו", "מבין", "ציפורני", "ידיו"]
def paragraph15 : List String := ["מידי", "אביר", "יעקב", "מי", "גרם", "לו", "שיחקק", "על", "אבני", "אפוד", "אלא", "אביר", "יעקב", "משם", "רועה", "אבן", "ישראל", "משם", "זכה", "ונעשה", "רועה", "שנאמר", "(תהלים", "פ,", "ב)", "רועה", "ישראל", "האזינה", "נוהג", "כצאן", "יוסף"]

def words : List String := paragraph14 ++ paragraph15
abbrev chain : List Person := [«rabbi-yochanan-b-napacha», «rabbi-meir»]
abbrev engraved (p : Person) (withstood : Bool) : Bool := decide (p = «joseph») && withstood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-meir» then decide ((words.drop 10).take 2 = ["ר'", "מאיר"]) else
  if p = «joseph» then decide ((words.drop 57).take 1 = ["יוסף"]) else
  false


def participant (p : Person) : Bool :=
  if p = «jacob» then decide ((paragraph15.drop 0).take 3 = ["מידי", "אביר", "יעקב"]) else
  false

theorem textualCase  :
    (participant «jacob» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 7).take 8 = ["א\"ר", "יוחנן", "משום", "ר'", "מאיר", "ששבה", "קשתו", "לאיתנו"]) ∧
    (chain.length = 2 ∧ chain.head? = some «rabbi-yochanan-b-napacha» ∧ chain.getLast? = some «rabbi-meir»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «jacob» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 30).take 7 = ["מי", "גרם", "לו", "שיחקק", "על", "אבני", "אפוד"]) ∧
    (engraved «joseph» true = true ∧ engraved «joseph» false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JosephOnTheStonesOfTheEphod
