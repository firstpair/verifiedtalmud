import VerifiedTalmud.Catalog
/-! 35a:2. One before eating and one after: two. The flags mark that the person blessed first and that he wants to taste. Tasting is permitted only after the blessing. -/
namespace Talmud.NoTastingBeforeTheBlessing
open Catalog

def words : List String := ["גמ׳", "מנא", "ה\"מ", "דתנו", "רבנן", "(ויקרא", "יט,", "כד)", "קדש", "הלולים", "לה'", "מלמד", "שטעונים", "ברכה", "לפניהם", "ולאחריהם", "מכאן", "אמר", "ר\"ע", "אסור", "לאדם", "שיטעום", "כלום", "קודם", "שיברך"]

abbrev blessingTimes (before after : Nat) : Nat := before + after
abbrev mayTaste (blessedFirst wantsToTaste : Bool) : Bool := !wantsToTaste || blessedFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 18).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (b a : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 11).take 5 = ["מלמד", "שטעונים", "ברכה", "לפניהם", "ולאחריהם"]) ∧
    (b = 1 → a = 1 → blessingTimes b a = 2) := by
  refine ⟨by decide, ?_⟩
  unfold blessingTimes
  omega

theorem consequence (b w : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 6 = ["אסור", "לאדם", "שיטעום", "כלום", "קודם", "שיברך"]) ∧
    (mayTaste b w = true ↔ w = false ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases w <;> decide

end Talmud.NoTastingBeforeTheBlessing
