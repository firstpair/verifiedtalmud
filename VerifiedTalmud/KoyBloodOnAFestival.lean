import VerifiedTalmud.Catalog
/-! 8a:8–11. If one slaughtered a koy on a Festival, one does not cover its blood, since covering is only doubtfully required. The first flag is that covering is certainly required; the second that prepared earth is at hand. It is unnecessary to say that an animal whose blood certainly needs covering may not be slaughtered when no prepared earth is available; the mishna teaches the doubtful koy so that joy of the Festival does not permit it. The first flag marks a duty to cover; the second prepared earth. -/
namespace Talmud.KoyBloodOnAFestival
open Catalog

def paragraph8 : List String := ["מיתיבי", "כוי", "אין", "שוחטין", "אותו", "ביו\"ט", "ואם", "שחטו", "אין", "מכסין", "את", "דמו", "ואי", "איתא", "לכסייה", "כדרב", "יהודה"]
def paragraph9 : List String := ["ולטעמיך", "לכסייה", "באפר", "כירה", "או", "בדקר", "נעוץ", "אלא", "דלית", "ליה", "הכא", "נמי", "דלית", "ליה"]
def paragraph10 : List String := ["אי", "הכי", "מאי", "איריא", "ספק", "אפילו", "ודאי", "נמי", "לא"]
def paragraph11 : List String := ["לא", "מבעיא", "קאמר", "לא", "מבעיא", "ודאי", "דלא", "לשחוט", "אבל", "ספק", "אימא", "משום", "שמחת", "יו\"ט", "לשחוט", "ולא", "לכסייה", "קמ\"ל"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev maySlaughter (mustCover haveEarth : Bool) := !mustCover || haveEarth
abbrev coverBlood (certainMitzva haveEarth : Bool) := certainMitzva && haveEarth

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 15).take 2 = ["כדרב", "יהודה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 6 = ["ואם", "שחטו", "אין", "מכסין", "את", "דמו"]) ∧
    (coverBlood false h = false ∧ coverBlood true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 43).take 5 = ["לא", "מבעיא", "ודאי", "דלא", "לשחוט"]) ∧
    (maySlaughter true h = h ∧ maySlaughter false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.KoyBloodOnAFestival
