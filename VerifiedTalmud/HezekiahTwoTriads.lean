import VerifiedTalmud.Catalog
/-! 10b:6–8. Positions of the six verbs identify distinct acts, with the book, serpent and bones in the first group. A selection of four distinct acts cannot draw exclusively from either group of three. -/
namespace Talmud.HezekiahTwoTriads
open Catalog

def paragraph6 : List String := ["תנו", "רבנן", "ששה", "דברים", "עשה", "חזקיהו", "המלך", "על", "ג'", "הודו", "לו", "ועל", "ג'", "לא", "הודו", "לו"]
def paragraph7 : List String := ["על", "ג'", "הודו", "לו", "גנז", "ספר", "רפואות", "והודו", "לו", "כתת", "נחש", "הנחשת", "והודו", "לו", "גירר", "עצמות", "אביו", "על", "מטה", "של", "חבלים", "והודו", "לו"]
def paragraph8 : List String := ["ועל", "ג'", "לא", "הודו", "לו", "סתם", "מי", "גיחון", "ולא", "הודו", "לו", "קצץ", "דלתות", "היכל", "ושגרם", "למלך", "אשור", "ולא", "הודו", "לו", "עבר", "ניסן", "בניסן", "ולא", "הודו", "לו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
def approved : List Nat := [20, 25, 30]
def opposed : List Nat := [44, 50, 59]

def inPassage (p : Person) : Bool :=
  if p = «hezekiah» then decide ((words.drop 5).take 2 = ["חזקיהו", "המלך"]) else
  false

theorem textualCase  :
    (inPassage «hezekiah» = true ∧
     (words.drop 2).take 5 = ["ששה", "דברים", "עשה", "חזקיהו", "המלך"] ∧
     (words.drop 20).take 3 = ["גנז", "ספר", "רפואות"] ∧
     (words.drop 44).take 3 = ["סתם", "מי", "גיחון"]) ∧
    ((approved ++ opposed).Nodup ∧ approved.length = 3 ∧ opposed.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «hezekiah» = true ∧
     (words.drop 7).take 4 = ["על", "ג'", "הודו", "לו"] ∧
     (words.drop 13).take 3 = ["לא", "הודו", "לו"]) ∧
    (a ≤ approved.length → b ≤ opposed.length → a + b = 4 → 1 ≤ a ∧ 1 ≤ b) := by
  refine ⟨by decide, ?_⟩
  change a ≤ 3 → b ≤ 3 → a + b = 4 → 1 ≤ a ∧ 1 ≤ b
  omega

end Talmud.HezekiahTwoTriads
