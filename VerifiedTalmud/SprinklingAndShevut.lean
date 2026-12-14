import VerifiedTalmud.Catalog
/-! 65b:12–13. The flags record whether the act serves a mitzva and whether it is prohibited only as shevut. Sprinkling serves a mitzva and is shevut, yet it does not override Shabbat. The number grades the prohibition: two for a labor, one for shevut. Slaughter, a labor, overrides Shabbat for the Paschal lamb, so the lighter shevut should override all the more. Rabbi Eliezer addresses Rabbi Yehoshua by name in the exchange. -/
namespace Talmud.SprinklingAndShevut
open Catalog

def paragraph12 : List String := ["א\"ל", "ר\"א", "מה", "זה", "יהושע", "מה", "ראיה", "רשות", "למצוה", "השיב", "רבי", "עקיבא", "ואמר", "הזאה", "תוכיח", "שהיא", "משום", "מצוה", "והיא", "משום", "שבות", "ואינה", "דוחה", "את", "השבת", "אף", "אתה", "אל", "תתמה", "על", "אלו", "שאף", "על", "פי", "שהן", "משום", "מצוה", "והן", "משום", "שבות", "לא", "ידחו", "את", "השבת"]
def paragraph13 : List String := ["אמר", "לו", "רבי", "אליעזר", "ועליה", "אני", "דן", "ומה", "אם", "שחיטה", "שהיא", "משום", "מלאכה", "דוחה", "את", "השבת", "הזאה", "שהיא", "משום", "שבות", "אינו", "דין", "שדוחה", "את", "השבת"]

def words : List String := paragraph12 ++ paragraph13
abbrev akivaOverrides (mitzva shevut : Bool) := mitzva && !shevut
abbrev severity (shevut : Bool) : Nat := if shevut then 1 else 2
abbrev eliezerOverrides (level : Nat) : Bool := decide (level ≤ 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 46).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 4).take 1 = ["יהושע"]) else
  if p = «rabbi-akiva» then decide ((words.drop 10).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 12 = ["הזאה", "תוכיח", "שהיא", "משום", "מצוה", "והיא", "משום", "שבות", "ואינה", "דוחה", "את", "השבת"]) ∧
    (akivaOverrides true s = !s ∧ akivaOverrides false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 51).take 18 = ["ומה", "אם", "שחיטה", "שהיא", "משום", "מלאכה", "דוחה", "את", "השבת", "הזאה", "שהיא", "משום", "שבות", "אינו", "דין", "שדוחה", "את", "השבת"]) ∧
    (severity true < severity false ∧ eliezerOverrides (severity false) = true ∧ eliezerOverrides (severity true) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SprinklingAndShevut
