import VerifiedTalmud.Catalog
/-! 47a:1, 47a:3–4. For Avimi’s question Rava cites inheritance. Assume the thing is initially controlled. In the example only a stipulation including death continues to bind the son after death. A vow against particular fruits binds oneself even for replacements. Leave Rami bar Ḥama’s extension to someone else as a free parameter. Both values fit the self-imposed case. -/
namespace Talmud.PersistenceAndSubstitutionOfVows
open Catalog

def paragraph1 : List String := ["האומר", "לחבירו", "וכו':", "בעי", "אבימי", "קונם", "לבית", "זה", "שאתה", "נכנס", "מת", "או", "שמכרו", "לאחר", "מהו", "אדם", "אוסר", "דבר", "שברשותו", "לכשיצא", "מרשותו", "או", "לא"]
def paragraph3 : List String := ["תנן", "התם", "קונם", "פירות", "האלו", "עלי", "קונם", "הן", "על", "פי", "קונם", "הן", "לפי", "אסור", "בחילופיהן", "ובגידוליהן"]
def paragraph4 : List String := ["בעי", "רמי", "בר", "חמא", "אמר", "קונם", "פירות", "האלו", "על", "פלוני", "מהו", "בחילופיהן", "מי", "אמרינן", "גבי", "דיליה", "הואיל", "ואדם", "אוסר", "פירות", "חבירו", "על", "עצמו", "אדם", "אוסר", "דבר", "שלא", "בא", "לעולם", "על", "עצמו", "גבי", "חבירו", "הואיל", "ואין", "אדם", "אוסר", "פירות", "חבירו", "על", "חבירו", "אין", "אדם", "אוסר", "דבר", "שלא", "בא", "לעולם", "על", "חבירו"]

def words : List String := paragraph1 ++ paragraph3 ++ paragraph4
def context47ap1 : List String := ["האומר", "לחבירו", "וכו':", "בעי", "אבימי", "קונם", "לבית", "זה", "שאתה", "נכנס", "מת", "או", "שמכרו", "לאחר", "מהו", "אדם", "אוסר", "דבר", "שברשותו", "לכשיצא", "מרשותו", "או", "לא"]
def context47ap2 : List String := ["אמר", "רבא", "ת\"ש", "האומר", "לבנו", "קונם", "שאי", "אתה", "נהנה", "לי", "ומת", "יירשנו", "בחייו", "ובמותו", "ומת", "לא", "יירשנו", "ש\"מ", "אדם", "אוסר", "דבר", "שברשותו", "לכשיצא", "מרשותו", "שמע", "מינה:"]
def context47ap4 : List String := ["בעי", "רמי", "בר", "חמא", "אמר", "קונם", "פירות", "האלו", "על", "פלוני", "מהו", "בחילופיהן", "מי", "אמרינן", "גבי", "דיליה", "הואיל", "ואדם", "אוסר", "פירות", "חבירו", "על", "עצמו", "אדם", "אוסר", "דבר", "שלא", "בא", "לעולם", "על", "עצמו", "גבי", "חבירו", "הואיל", "ואין", "אדם", "אוסר", "פירות", "חבירו", "על", "חבירו", "אין", "אדם", "אוסר", "דבר", "שלא", "בא", "לעולם", "על", "חבירו"]
def binds (stillOwned express : Bool) := stillOwned || express
def replacements (self extendToOther : Bool) := self || extendToOther
def inPassage (p : Person) : Bool :=
  if p = «avimi» then decide ((context47ap1.drop 3).take 2 = ["בעי", "אבימי"]) else
  if p = «rava» then decide ((context47ap2.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rami-b-hama» then decide ((context47ap4.drop 0).take 4 = ["בעי", "רמי", "בר", "חמא"]) else
  false

theorem afterDeath (stip : Bool) :
    (inPassage «avimi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 4 = ["לכשיצא", "מרשותו", "או", "לא"]) ∧
    (((context47ap2.drop 12).take 5 = ["בחייו", "ובמותו", "ומת", "לא", "יירשנו"]) ∧ (binds true stip = true ∧ binds false stip = stip)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases stip <;> decide

theorem questionRemains (choice : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 36).take 3 = ["אסור", "בחילופיהן", "ובגידוליהן"] ∧
     (words.drop 49).take 2 = ["מהו", "בחילופיהן"]) ∧
    (replacements true choice = true ∧ replacements false choice = choice) := by
  refine ⟨by decide, ?_⟩
  cases choice <;> decide

end Talmud.PersistenceAndSubstitutionOfVows
