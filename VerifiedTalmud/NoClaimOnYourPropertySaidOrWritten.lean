import VerifiedTalmud.Catalog
/-! 83a:3–5. The husband loses both produce in her lifetime and inheritance. The first flag marks a husband before he acquires her property, the second partners in a field. A bare waiver to a fellow owner does not convey his share; Rabbi Hiyya’s version speaks of a husband who says it, not writes it. Rabban Shimon ben Gamliel’s dissent appears only as an abbreviation and is not named. -/
namespace Talmud.NoClaimOnYourPropertySaidOrWritten
open Catalog

def paragraph3 : List String := ["כתב", "לה", "דין", "ודברים", "אין", "לי", "בנכסיך", "ובפירותיהן", "ובפירי", "פירותיהן", "בחייך", "ובמותך", "אינו", "אוכל", "פירות", "בחייה", "ואם", "מתה", "אינו", "יורשה", "רשב\"ג", "אומר", "אם", "מתה", "יירשנה", "מפני", "שמתנה", "על", "מה", "שכתוב", "בתורה", "וכל", "המתנה", "על", "מה", "שכתוב", "בתורה", "תנאו", "בטל:"]
def paragraph4 : List String := ["גמ׳", "תני", "רבי", "חייא", "האומר", "לאשתו"]
def paragraph5 : List String := ["וכי", "כתב", "לה", "הכי", "מאי", "הוי", "והתניא", "האומר", "לחבירו", "דין", "ודברים", "אין", "לי", "על", "שדה", "זו", "ואין", "לי", "עסק", "בה", "וידי", "מסולקת", "הימנה", "לא", "אמר", "כלום"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev waiverHolds (marriedCouple betweenPartners : Bool) := marriedCouple && !betweenPartners

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 42).take 1 = ["חייא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 12).take 8 = ["אינו", "אוכל", "פירות", "בחייה", "ואם", "מתה", "אינו", "יורשה"]) ∧
    (waiverHolds true false = true ∧ waiverHolds m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 52).take 9 = ["האומר", "לחבירו", "דין", "ודברים", "אין", "לי", "על", "שדה", "זו"]) ∧
    (waiverHolds false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NoClaimOnYourPropertySaidOrWritten
