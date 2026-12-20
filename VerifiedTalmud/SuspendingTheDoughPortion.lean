import VerifiedTalmud.Catalog
/-! 6b:15. The teaching begins at the end of the page. Use eating and burning as the two decisions. Assume the ordinary permissions for a priest and no independent impediment. Suspension is the unique case excluding both actions. Abaye and Rava distinguish a lesser doubt from the stronger example of two paths. Model the resulting suspension in the weaker case. Even a secure prohibition on eating cannot by itself license burning. -/
namespace Talmud.SuspendingTheDoughPortion
open Catalog

def words : List String := ["תנא"]
def context7ap1 : List String := ["וחלתה", "תלויה", "לא", "אוכלין", "ולא", "שורפין", "באיזה", "ספק", "אמרו", "בספק", "חלה", "מאי", "ספק", "חלה"]
def context6bp14 : List String := ["עד", "שלא", "גלגלה", "תעשה", "בטומאה", "חולין", "נינהו", "ומותר", "לגרום", "טומאה", "לחולין", "שבארץ", "ישראל", "משגלגלה", "תעשה", "בטהרה", "חולין", "הטבולין", "לחלה", "כחלה", "דמו", "ואסור", "לגרום", "טומאה", "לחלה"]
def context7ap2 : List String := ["אביי", "ורבא", "דאמרי", "תרוייהו", "שלא", "תאמר", "בהוכחות", "שנינו", "כמו", "שני", "שבילין", "דהתם", "חולין", "גרידא", "נמי", "מטמו"]
def context7ap3 : List String := ["אלא", "בנשען", "דתנן", "זב", "וטהור", "שהיו", "פורקין", "מן", "החמור", "או", "טוענין", "בזמן", "שמשאן", "כבד", "טמא", "משאן", "קל", "טהור", "וכולן", "טהורין", "לבני", "הכנסת", "וטמאין", "לתרומה"]


inductive Finding where
  | clean | doubtful | impure
  deriving DecidableEq
def disposition : Finding → Bool × Bool
  | .clean => (true,false)
  | .doubtful => (false,false)
  | .impure => (false,true)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context7ap2.drop 0).take 1 = ["אביי"]) else
  if p = «rava» then decide ((context7ap2.drop 1).take 3 = ["ורבא", "דאמרי", "תרוייהו"]) else
  false

theorem portion (f : Finding) :
    ((context7ap1.drop 0).take 6 = ["וחלתה", "תלויה", "לא", "אוכלין", "ולא", "שורפין"] ∧
     (context6bp14.drop 13).take 3 = ["משגלגלה", "תעשה", "בטהרה"] ∧
     (words.drop 0).take 1 = ["תנא"]) ∧
    (disposition f = (false,false) ↔ f = .doubtful) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem classification :
    ((context7ap1.drop 0).take 6 = ["וחלתה", "תלויה", "לא", "אוכלין", "ולא", "שורפין"] ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (context7ap3.drop 0).take 2 = ["אלא", "בנשען"] ∧
     (words.drop 0).take 1 = ["תנא"]) ∧
    ((disposition .doubtful).1 = (disposition .impure).1 ∧ (disposition .doubtful).2 ≠ (disposition .impure).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SuspendingTheDoughPortion
