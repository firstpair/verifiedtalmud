import VerifiedTalmud.Catalog
/-! 7a:16–18. Severity is a number: transgressions punished by excision rank above neglect of a positive command. If the offering atones up to the graver level, it atones for anything lighter. The flags mark a person who owes a sin offering and one who owes a burnt offering. Slaughtered for one who owes a sin offering it is unfit; for one who owes only a burnt offering it is fit. -/
namespace Talmud.RavaSinOfferingForAnother
open Catalog

def paragraph16 : List String := ["ואמר", "רבא", "חטאת", "ששחטה", "על", "מי", "שאינו", "מחוייב", "כלום", "פסולה", "שאין", "לך", "אדם", "בישראל", "שאינו", "מחוייב", "עשה"]
def paragraph17 : List String := ["ואמר", "רבא", "חטאת", "מכפרת", "על", "חייבי", "עשה", "מק\"ו", "על", "חייבי", "כריתות", "מכפרת", "על", "חייבי", "עשה", "לא", "כל", "שכן"]
def paragraph18 : List String := ["למימרא", "דבת", "מינה", "היא", "והאמר", "רבא", "חטאת", "ששחטה", "על", "מי", "שמחוייב", "חטאת", "פסולה", "על", "מי", "שמחוייב", "עולה", "כשרה"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev atones (severity cap : Nat) : Prop := severity ≤ cap
abbrev fitFor (owesSin owesBurnt : Bool) := !owesSin && owesBurnt

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 39).take 2 = ["והאמר", "רבא"]) else
  false

theorem textualCase (k c e : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 25).take 7 = ["על", "חייבי", "כריתות", "מכפרת", "על", "חייבי", "עשה"]) ∧
    (atones k c → e < k → atones e c) := by
  refine ⟨by decide, ?_⟩
  unfold atones
  omega

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 48).take 5 = ["על", "מי", "שמחוייב", "עולה", "כשרה"]) ∧
    (fitFor true b = false ∧ fitFor false true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RavaSinOfferingForAnother
