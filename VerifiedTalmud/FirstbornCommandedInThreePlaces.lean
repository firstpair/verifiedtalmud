import VerifiedTalmud.Catalog
/-! 4b:22–23. In three: Egypt, the wilderness, and entry into the Land. The count of places is the sum of the three flags taken as numbers; with all three it is three. They were commanded in three places, but sanctified the firstborn in only some of them: Egypt and the Land, not the wilderness. The count is the number of places of actual sanctification. -/
namespace Talmud.FirstbornCommandedInThreePlaces
open Catalog

def paragraph22 : List String := ["תא", "שמע", "נמצאת", "אתה", "אומר", "בשלשה", "מקומות", "קדשו", "בכורות", "לישראל", "במצרים", "ובמדבר", "ובכניסתן", "ישראל", "לארץ", "במצרים", "מהו", "אומר", "(שמות", "יג,", "ב)", "קדש", "לי", "כל", "בכור", "במדבר", "הוא", "אומר", "(במדבר", "ח,", "יז)", "כי", "לי", "כל", "בכור", "בבני", "ישראל", "בכניסתם", "לארץ", "הוא", "אומר", "והיה", "כי", "יביאך", "והעברת"]
def paragraph23 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "בשלשה", "מקומות", "הוזהרו", "על", "הבכורות", "ליקדש", "ולא", "קדשו", "ובמצרים", "נמי", "לא", "קדוש", "הא", "קאמרי'", "דקדוש", "ה\"ק", "מהן", "קדשו", "ומהן", "לא", "קדשו"]

def words : List String := paragraph22 ++ paragraph23
abbrev places : Nat := 3
abbrev sanctified (egypt wilderness land : Bool) : Nat := (if egypt then 1 else 0) + (if wilderness then 1 else 0) + (if land then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 46).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 5).take 5 = ["בשלשה", "מקומות", "קדשו", "בכורות", "לישראל"]) ∧
    (sanctified true true true = places ∧ places = n + 3 - n) := by
  refine ⟨by decide, ?_⟩
  simp [sanctified, places] <;> omega

theorem consequence (n : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 66).take 5 = ["מהן", "קדשו", "ומהן", "לא", "קדשו"]) ∧
    (sanctified true false true = 2 ∧ sanctified true false true + n < places + n) := by
  refine ⟨by decide, ?_⟩
  simp [sanctified, places] <;> omega

end Talmud.FirstbornCommandedInThreePlaces
