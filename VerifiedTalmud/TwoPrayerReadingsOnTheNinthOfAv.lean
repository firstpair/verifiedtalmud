import VerifiedTalmud.Catalog
/-! 54b:11. Treat Ne’ila as permitted on both days. Its omission differentiates an obligatory communal fast prayer from an optional additional prayer on the Ninth of Av. The alternative construes the contrast in terms of the expanded Amida. Use the eighteen standard blessings as baseline. No conclusion about the obligation of Ne’ila follows from this count. -/
namespace Talmud.TwoPrayerReadingsOnTheNinthOfAv
open Catalog

def words : List String := ["התם", "חובה", "הכא", "רשות", "ואיבעית", "אימא", "מאי", "אינו", "כתענית", "ציבור", "לעשרים", "וארבעה"]

def context54bp10 : List String := ["אלא", "מאי", "אינו", "כתענית", "ציבור", "לתפילת", "נעילה", "והאמר", "ר'", "יוחנן", "ולואי", "שיתפלל", "אדם", "והולך", "כל", "היום", "כולו"]
def complies (required recited : Bool) := !required || recited
def blessings (extra : Nat) := 18 + extra
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context54bp10.drop 8).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (said : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["התם", "חובה", "הכא", "רשות"]) ∧
    (((context54bp10.drop 5).take 2 = ["לתפילת", "נעילה"]) ∧ (complies true said ≠ complies false said ↔ said = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases said <;> decide

theorem consequence (n : Nat) :
    ((words.drop 4).take 8 = ["ואיבעית", "אימא", "מאי", "אינו", "כתענית", "ציבור", "לעשרים", "וארבעה"]) ∧
    ((blessings n = 24 ↔ n = 6) ∧ blessings 0 < 24) := by
  refine ⟨by decide, ?_⟩
  unfold blessings
  omega

end Talmud.TwoPrayerReadingsOnTheNinthOfAv
