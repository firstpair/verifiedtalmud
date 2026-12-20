import VerifiedTalmud.Catalog
import VerifiedTalmud.WhatDamageFamiliesShare
/-! 2b:1. Compare only the four kinds listed for the specified primary sources and their immediate derivatives. Both levels affect food and drinks. This comparison sets up Rav Pappa’s separate question about which damage subcategories resemble their principals. -/
namespace Talmud.RecipientsOfPrimaryAndSecondaryImpurity
open Catalog

def words : List String := ["וטמא", "מת", "תולדותיהן", "לאו", "כיוצא", "בהן", "דאילו", "אב", "מטמא", "אדם", "וכלים", "ואילו", "תולדות", "אוכלין", "ומשקין", "מטמא", "אדם", "וכלים", "לא", "מטמא"]
def context2bp2 : List String := ["הכא", "מאי", "אמר", "רב", "פפא", "יש", "מהן", "כיוצא", "בהן", "ויש", "מהן", "לאו", "כיוצא", "בהן"]


inductive Recipient where
  | person | vessel | food | drink
  deriving DecidableEq
def receives (principal : Bool) : Recipient → Bool
  | .person | .vessel => WhatDamageFamiliesShare.transmits principal true
  | .food | .drink => WhatDamageFamiliesShare.transmits principal false

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context2bp2.drop 2).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem difference (r : Recipient) :
    ((words.drop 6).take 5 = ["דאילו", "אב", "מטמא", "אדם", "וכלים"] ∧
     (words.drop 16).take 4 = ["אדם", "וכלים", "לא", "מטמא"]) ∧
    ((receives true r ≠ receives false r ↔ r = .person ∨ r = .vessel)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem overlap (r : Recipient) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 12).take 4 = ["תולדות", "אוכלין", "ומשקין", "מטמא"]) ∧
    ((receives false r = true ↔ r = .food ∨ r = .drink) ∧ (receives false r = true → receives true r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RecipientsOfPrimaryAndSecondaryImpurity
