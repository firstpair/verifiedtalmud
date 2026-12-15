import VerifiedTalmud.Catalog
/-! 83a:7–8. Uncircumcised, acute mourner and seated priests are under a prohibition only; for a blemished priest and for intentional misuse Rabbi says death and the Rabbis say a prohibition. The flags select Rabbi’s view and mark the case. Rabbi, Rabbi Yehuda HaNasi; anyone the model marks as holding the death view is he. -/
namespace Talmud.BlemishedPriestDeathOrWarning
open Catalog

def paragraph7 : List String := ["אבל", "ערל", "ואונן", "ויושב", "אינן", "במיתה", "אלא", "באזהרה", "בעל", "מום", "רבי", "אומר", "במיתה", "וחכ\"א", "באזהרה"]
def paragraph8 : List String := ["הזיד", "במעילה", "רבי", "אומר", "במיתה", "וחכ\"א", "באזהרה"]

def words : List String := paragraph7 ++ paragraph8
abbrev death (rabbiView listed : Bool) : Bool := rabbiView && listed
abbrev deathView (p : Person) : Bool := decide (p = «rabi»)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 10).take 3 = ["רבי", "אומר", "במיתה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 8 = ["אבל", "ערל", "ואונן", "ויושב", "אינן", "במיתה", "אלא", "באזהרה"]) ∧
    (death true true = true ∧ death false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 15).take 5 = ["הזיד", "במעילה", "רבי", "אומר", "במיתה"]) ∧
    (∀ p : Person, deathView p = true → p = «rabi») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.BlemishedPriestDeathOrWarning
