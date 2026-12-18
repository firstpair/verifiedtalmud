import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NaamanEquivalence
open Catalog
set_option autoImplicit false

def credit (p : Person) (n r : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (n≤1 ∧ r≤1 ∧ 1+n+r=2)

def attribution8 : List String := ["לא", "היו", "קוברין", "כו':", "וכל", "כך", "למה", "לפי", "שאין", "קוברין", "רשע", "אצל", "צדיק", "דאמר", "ר'", "אחא", "בר", "חנינא", "מנין", "שאין", "קוברין", "רשע", "אצל", "צדיק", "שנאמר", "(מלכים", "ב", "יג,", "כא)", "ויהי", "הם", "קוברים", "איש", "והנה", "ראו", "את", "הגדוד", "וישליכו", "את", "האיש", "בקבר", "אלישע", "ויגע", "האיש", "בעצמות", "אלישע", "ויחי", "ויקם", "על", "רגליו"]
def attribution9 : List String := ["אמר", "ליה", "רב", "פפא", "ודילמא", "לאיקיומא", "(מלכים", "ב", "ב,", "ט)", "ויהי", "נא", "פי", "שנים", "ברוחך", "אלי", "אמר", "ליה", "אי", "הכי", "היינו", "דתניא", "על", "רגליו", "עמד", "ולביתו", "לא", "הלך"]
def attribution10 : List String := ["אלא", "ויהי", "נא", "פי", "שנים", "היכי", "משכחת", "לה", "דאחייא", "א\"ל", "רבי", "יוחנן", "שריפא", "צרעת", "נעמן", "שהיא", "שקולה", "כמת", "דכתיב", "(במדבר", "יב,", "יב)", "אל", "נא", "תהי", "כמת"]

def participant (p : Person) : Bool :=
  if p = «aha-bar-hanina-sanhedrin-47a» then decide ((attribution8.drop 14).take 4 = ["ר'", "אחא", "בר", "חנינא"]) else
  if p = «elisha» then decide ((attribution8.drop 40).take 2 = ["בקבר", "אלישע"]) else
  if p = «rav-pappa» then decide ((attribution9.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «elijah» then decide ((attribution9.drop 12).take 4 = ["פי", "שנים", "ברוחך", "אלי"]) else
  if p = «naaman» then decide ((attribution10.drop 14).take 1 = ["נעמן"]) else
  false

theorem need (n : Nat) (h : credit «rabbi-yochanan-b-napacha» n 0) : (participant «aha-bar-hanina-sanhedrin-47a» = true ∧
     participant «elisha» = true ∧
     participant «rav-pappa» = true ∧
     participant «elijah» = true ∧
     participant «naaman» = true) ∧
    (n=1 ∧ ¬credit «rabbi-yochanan-b-napacha» n 1) := by
  refine ⟨by decide, ?_⟩
  unfold credit at *
  grind

theorem alternatives (n r : Nat) (x : credit «rabbi-yochanan-b-napacha» n r) : (participant «aha-bar-hanina-sanhedrin-47a» = true ∧
     participant «elisha» = true ∧
     participant «rav-pappa» = true ∧
     participant «elijah» = true ∧
     participant «naaman» = true) ∧
    ((n=1 ↔ r=0) ∧ (r=1 ↔ n=0)) := by
  refine ⟨by decide, ?_⟩
  unfold credit at *
  grind

end Talmud.NaamanEquivalence
