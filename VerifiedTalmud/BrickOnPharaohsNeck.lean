import VerifiedTalmud.Catalog
/-! 11a:14–15. The flags mark that the speaker curses himself and that he hangs the curse on another. Rabbi Abba bar Kahana reads Pharaoh’s words as such a deflected curse, which needs both. The flags mark that the Israelite pleaded he was delicate and that Pharaoh himself had worn the brick-mould. The school of Rabbi Elazar son of Rabbi Shimon teaches that the plea was refused on that ground. -/
namespace Talmud.BrickOnPharaohsNeck
open Catalog

def paragraph14 : List String := ["(שמות", "א,", "י)", "ונלחם", "בנו", "ועלה", "מן", "הארץ", "ועלינו", "מיבעי", "ליה", "א\"ר", "אבא", "בר", "כהנא", "כאדם", "שמקלל", "את", "עצמו", "ותולה", "קללתו", "בחבירו"]
def paragraph15 : List String := ["(שמות", "א,", "יא)", "וישימו", "עליו", "שרי", "מסים", "עליהם", "מיבעי", "ליה", "תנא", "דבי", "ר'", "אלעזר", "בר'", "שמעון", "מלמד", "שהביאו", "מלבן", "ותלו", "לו", "לפרעה", "בצוארו", "וכל", "אחד", "ואחד", "מישראל", "שאמר", "להם", "איסטניס", "אני", "אמרו", "לו", "כלום", "איסטניס", "אתה", "יותר", "מפרעה"]

def words : List String := paragraph14 ++ paragraph15
abbrev curseDeflected (cursesSelf hangsOnOther : Bool) : Bool := cursesSelf && hangsOnOther
abbrev excuseRefused (claimsDelicate pharaohWorked : Bool) : Bool := claimsDelicate && pharaohWorked

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 12).take 3 = ["אבא", "בר", "כהנא"]) else
  if p = «pharaoh» then decide ((words.drop 43).take 1 = ["לפרעה"]) else
  false

theorem textualCase (c h : Bool) :
    (inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «pharaoh» = true ∧
     (words.drop 15).take 7 = ["כאדם", "שמקלל", "את", "עצמו", "ותולה", "קללתו", "בחבירו"]) ∧
    (curseDeflected c h = true ↔ c = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

theorem consequence (d p : Bool) :
    (inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «pharaoh» = true ∧
     (words.drop 55).take 5 = ["כלום", "איסטניס", "אתה", "יותר", "מפרעה"]) ∧
    (excuseRefused d p = true ↔ d = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

end Talmud.BrickOnPharaohsNeck
