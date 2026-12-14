import VerifiedTalmud.Catalog
/-! 39b:12–13. A Shabbat limit is taken as two thousand cubits; the passage gives eight limits. The first flag marks that incense was once burned there, the second that the sanctuary still stands. The elder smelled it at Shiloh long after its sanctuary was gone. Rabbi Yosei ben Dolgai, who reports his father’s goats sneezing, has no catalog entry. -/
namespace Talmud.IncenseSmeltAtShiloh
open Catalog

def paragraph12 : List String := ["וציר", "דלתות", "ההיכל", "נשמע", "בשמונה", "תחומי", "שבת", "עזים", "שביריחו", "היו", "מתעטשות", "מריח", "הקטורת", "נשים", "שביריחו", "אינן", "צריכות", "להתבשם", "מריח", "קטורת", "כלה", "שבירושלים", "אינה", "צריכה", "להתקשט", "מריח", "קטורת"]
def paragraph13 : List String := ["אמר", "רבי", "(יוסי", "בן", "דולגאי)", "עזים", "היו", "לאבא", "בהרי", "(מכמר)", "והיו", "מתעטשות", "מריח", "הקטורת", "אמר", "רבי", "חייא", "בר", "אבין", "אמר", "רבי", "יהושע", "בן", "קרחה", "סח", "לי", "זקן", "אחד", "פעם", "אחת", "הלכתי", "לשילה", "והרחתי", "ריח", "קטורת", "מבין", "כותליה"]

def words : List String := paragraph12 ++ paragraph13
abbrev distance (limits cubitsPerLimit : Nat) : Nat := limits * cubitsPerLimit
abbrev smelled (burnedThere stillStanding : Bool) : Bool := burnedThere

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 42).take 4 = ["רבי", "חייא", "בר", "אבין"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 47).take 4 = ["רבי", "יהושע", "בן", "קרחה"]) else
  false

theorem textualCase (c : Nat) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 3).take 4 = ["נשמע", "בשמונה", "תחומי", "שבת"]) ∧
    (c = 2000 → distance 8 c = 16000) := by
  refine ⟨by decide, ?_⟩
  unfold distance
  omega

theorem consequence (b s : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 57).take 5 = ["הלכתי", "לשילה", "והרחתי", "ריח", "קטורת"]) ∧
    (smelled true false = true ∧ (smelled b s = true → b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.IncenseSmeltAtShiloh
