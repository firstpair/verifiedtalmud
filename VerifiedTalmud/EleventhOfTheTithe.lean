import VerifiedTalmud.Catalog
/-! 91b:8–10. Animals are counted in tens; the tenth is the tithe and the eleventh, called tithe by mistake, is offered as a peace offering. Abaye derives the burnt offering of a woman after childbirth from the end of the verse. The first flag says the offering is secondary, the second that it is stricter. Nowhere in the Torah is the secondary stricter than the primary. -/
namespace Talmud.EleventhOfTheTithe
open Catalog

def paragraph8 : List String := ["אמר", "אביי", "עולת", "יולדת", "מסיפא", "דקרא", "נפקא"]
def paragraph9 : List String := ["דתניא", "רבי", "נתן", "אומר", "לכבש", "זו", "עולת", "יולדת", "האחד", "זה", "אחד", "עשר", "של", "מעשר", "[שקרב", "שלמים]"]
def paragraph10 : List String := ["שלא", "מצינו", "לה", "בכל", "התורה", "שיהא", "טפל", "חמור", "מן", "העיקר"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev isTithe (n : Nat) : Bool := n % 10 == 0
abbrev allowedPattern (secondary stricter : Bool) : Bool := !(secondary && stricter)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 8).take 2 = ["רבי", "נתן"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 15).take 6 = ["האחד", "זה", "אחד", "עשר", "של", "מעשר"]) ∧
    (isTithe 10 = true ∧ isTithe 11 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 23).take 10 = ["שלא", "מצינו", "לה", "בכל", "התורה", "שיהא", "טפל", "חמור", "מן", "העיקר"]) ∧
    (allowedPattern a b = false ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.EleventhOfTheTithe
