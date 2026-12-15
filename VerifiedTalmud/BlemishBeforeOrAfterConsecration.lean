import VerifiedTalmud.Catalog
/-! 15b:9–12. The first flag says the blemish preceded the consecration, the second that the animal was redeemed. The baraita that supports Rav Sheshet treats them like non-sacred animals in everything: their offspring are non-sacred and may be assigned to any offering. Then they stay like consecrated property in everything, apart from being permitted to eat: their offspring are sacred and may not be assigned to another offering. The flag says we speak of the offspring. -/
namespace Talmud.BlemishBeforeOrAfterConsecration
open Catalog

def paragraph9 : List String := ["תניא", "כוותיה", "דרב", "ששת", "קדשים", "שקדם", "מום", "קבוע", "להקדישן", "ונפדו", "חייבין", "בבכורה", "ובמתנות", "בין", "לפני", "פדיונן", "בין", "לאחר", "פדיונן", "הגוזז", "והעובד", "בהן", "אינו", "סופג", "את", "הארבעים", "בין", "לפני", "פדיונן", "בין", "לאחר", "פדיונן", "אין", "עושין", "תמורה"]
def paragraph10 : List String := ["ולפני", "פדיונן", "מועלין", "בהן", "ולאחר", "פדיונן", "אין", "מועלין", "בהן", "וולדותיהן", "חול", "ונפדין", "תמימים", "ומתפיסן", "לכל", "זבח", "שירצה", "כללו", "של", "דבר", "הרי", "הן", "כחולין", "לכל", "דבריהם", "אין", "לך", "בהם", "אלא", "מצות", "עלוי", "בלבד"]
def paragraph11 : List String := ["אבל", "קדם", "הקדישן", "את", "מומן", "או", "מום", "עובר", "להקדישן", "ולאחר", "מכאן", "נולד", "מום", "קבוע", "ונפדו", "פטורין", "מן", "הבכורה", "ומן", "המתנות", "בין", "לפני", "פדיונן", "בין", "לאחר", "פדיונן", "הגוזז", "והעובד", "בהן", "סופג", "את", "הארבעים", "ובין", "לפני", "פדיונן", "בין", "לאחר", "פדיונן", "עושין", "תמורה"]
def paragraph12 : List String := ["לפני", "פדיונן", "מועלין", "בהן", "ולאחר", "פדיונן", "אין", "מועלין", "בהן", "וולדותיהן", "קודש", "ואין", "ניפדין", "תמימין", "ואין", "מתפיסן", "לכל", "זבח", "שירצה", "כללו", "של", "דבר", "הרי", "הן", "כהקדש", "לכל", "דבריהם", "ואין", "לך", "בהן", "אלא", "היתר", "אכילה", "בלבד"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev treatedAsNonSacred (blemishFirst redeemed : Bool) : Bool := blemishFirst && redeemed
abbrev mayAssignToAnyOffering (blemishFirst : Bool) (offspring : Bool) : Bool := blemishFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 4 = ["תניא", "כוותיה", "דרב", "ששת"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 44).take 8 = ["וולדותיהן", "חול", "ונפדין", "תמימים", "ומתפיסן", "לכל", "זבח", "שירצה"]) ∧
    (treatedAsNonSacred true true = true ∧ mayAssignToAnyOffering true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (r o : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 121).take 5 = ["ואין", "מתפיסן", "לכל", "זבח", "שירצה"]) ∧
    (treatedAsNonSacred false r = false ∧ mayAssignToAnyOffering false o = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> decide

end Talmud.BlemishBeforeOrAfterConsecration
