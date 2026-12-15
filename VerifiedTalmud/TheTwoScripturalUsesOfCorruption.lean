import VerifiedTalmud.Catalog
/-! 57a:11–12. Limit the classification to the two senses identified by the school of Rabbi Yishmael and the two supporting passages. Contrast the Flood narrative with the warning about a graven image. -/
namespace Talmud.TheTwoScripturalUsesOfCorruption
open Catalog

def paragraph11 : List String := ["לעולם", "גמיר", "והני", "רחמנא", "רבינהו", "דכתיב", "(ויקרא", "כב,", "כה)", "כי", "משחתם", "בהם", "מום", "בם", "לא", "ירצו", "לכם", "ותאנא", "דבי", "רבי", "ישמעאל", "כל", "מקום", "שנאמר", "בו", "השחתה", "אינו", "אלא", "דבר", "ערוה", "ועבודה", "זרה"]
def paragraph12 : List String := ["דבר", "ערוה", "דכתיב", "(בראשית", "ו,", "יב)", "כי", "השחית", "כל", "בשר", "את", "דרכו", "על", "הארץ", "עבודה", "זרה", "דכתיב", "(דברים", "ד,", "טז)", "פן", "תשחיתון", "ועשיתם", "לכם", "פסל", "תמונת", "כל", "סמל", "תבנית", "זכר", "או", "נקבה"]

def words : List String := paragraph11 ++ paragraph12
inductive Citation where | flood | image deriving DecidableEq
inductive Sense where | sexualMisconduct | idolatry deriving DecidableEq
abbrev meaning : Citation → Sense | .flood => .sexualMisconduct | .image => .idolatry

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 19).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (s : Sense) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 17).take 15 = ["ותאנא", "דבי", "רבי", "ישמעאל", "כל", "מקום", "שנאמר", "בו", "השחתה", "אינו", "אלא", "דבר", "ערוה", "ועבודה", "זרה"]) ∧
    (∃ c, meaning c = s) := by
  refine ⟨by decide, ?_⟩
  cases s; exact ⟨.flood, rfl⟩; exact ⟨.image, rfl⟩

theorem consequence (c : Citation) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 38).take 8 = ["כי", "השחית", "כל", "בשר", "את", "דרכו", "על", "הארץ"] ∧
     (words.drop 52).take 5 = ["פן", "תשחיתון", "ועשיתם", "לכם", "פסל"]) ∧
    (meaning c = .idolatry ↔ c = .image) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheTwoScripturalUsesOfCorruption
