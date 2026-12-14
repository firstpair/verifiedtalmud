import VerifiedTalmud.Catalog
/-! 97a:15–17. Rav Yitzḥak son of Rav Yehuda reports his father’s explanation. If carrying pair by pair would finish before sunset he does that. The mishna speaks of danger from gentiles. Where the danger is bandits he carries them in stages of less than four cubits. -/
namespace Talmud.PairsBeforeSunset
open Catalog

def paragraph15 : List String := ["מצאן", "צבתים", "או", "כריכות", "וכו':", "מאי", "צבתים", "ומאי", "כריכות", "אמר", "רב", "יהודה", "אמר", "רב", "הן", "הן", "צבתים", "הן", "הן", "כריכות", "צבתים", "זווי", "זווי", "כריכות", "דכריכן", "טובא:"]
def paragraph16 : List String := ["מחשיך", "עליהן", "ומביאן:", "ואמאי", "לעיילינהו", "זוג", "זוג", "אמר", "רב", "יצחק", "בריה", "דרב", "יהודה", "לדידי", "מיפרשא", "ליה", "מיניה", "דאבא", "כל", "שאילו", "מכניסן", "זוג", "זוג", "וכלות", "קודם", "שקיעת", "החמה", "מכניסן", "זוג", "זוג", "ואי", "לא", "מחשיך", "עליהן", "ומביאן:"]
def paragraph17 : List String := ["ובסכנה", "מכסן", "והולך:", "והתניא", "ובסכנה", "מוליכן", "פחות", "פחות", "מארבע", "אמות", "אמר", "רב", "לא", "קשיא", "הא", "בסכנת", "נכרי", "הא", "בסכנת", "לסטים"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev waits (many doneBySunset : Bool) := many && !doneBySunset
abbrev covers (gentileDanger bandits : Bool) := gentileDanger && !bandits

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 4 = ["רב", "יהודה", "אמר", "רב"]) else
  if p = «rav-yitzhak-b-rav-yehudah» then decide ((words.drop 34).take 5 = ["רב", "יצחק", "בריה", "דרב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 71).take 4 = ["אמר", "רב", "לא", "קשיא"]) else
  false

theorem textualCase (m d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 44).take 12 = ["כל", "שאילו", "מכניסן", "זוג", "זוג", "וכלות", "קודם", "שקיעת", "החמה", "מכניסן", "זוג", "זוג"]) ∧
    (waits m d = true ↔ m = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

theorem consequence (g b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 75).take 6 = ["הא", "בסכנת", "נכרי", "הא", "בסכנת", "לסטים"]) ∧
    (covers g b = true ↔ g = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases b <;> decide

end Talmud.PairsBeforeSunset
