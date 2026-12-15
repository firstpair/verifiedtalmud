import VerifiedTalmud.Catalog
/-! 54a:14–15. Three crossings (the sea, the Jordan, the streams of Arnon), three stones (the hailstones of Beit Ḥoron, the stone Og sought to throw, the stone Moses sat on while Joshua fought Amalek) and two more (Lot’s wife and the wall of Jericho): eight. The flags mark that the site is a crossing and that a verse states the miracle. Both hold for the sea and the Jordan; the Gemara then asks about Arnon. -/
namespace Talmud.PlacesOfMiraclesFromTheSeaToJericho
open Catalog

def paragraph14 : List String := ["תנו", "רבנן", "הרואה", "מעברות", "הים", "ומעברות", "הירדן", "מעברות", "נחלי", "ארנון", "אבני", "אלגביש", "במורד", "בית", "חורון", "ואבן", "שבקש", "לזרוק", "עוג", "מלך", "הבשן", "על", "ישראל", "ואבן", "שישב", "עליה", "משה", "בשעה", "שעשה", "יהושע", "מלחמה", "בעמלק", "ואשתו", "של", "לוט", "וחומת", "יריחו", "שנבלעה", "במקומה", "על", "כולן", "צריך", "שיתן", "הודאה", "ושבח", "לפני", "המקום"]
def paragraph15 : List String := ["בשלמא", "מעברות", "הים", "דכתיב", "(שמות", "יד,", "טז)", "ויבאו", "בני", "ישראל", "בתוך", "הים", "ביבשה", "מעברות", "הירדן", "דכתיב", "(יהושע", "ג,", "יז)", "ויעמדו", "הכהנים", "נושאי", "הארון", "ברית", "ה'", "בחרבה", "בתוך", "הירדן", "הכן", "וכל", "ישראל", "עוברים", "בחרבה", "עד", "אשר", "תמו", "כל", "הגוי", "לעבור", "את", "הירדן"]

def words : List String := paragraph14 ++ paragraph15
abbrev miracleSites (crossings stones others : Nat) : Nat := crossings + stones + others
abbrev explicitMiracle (crossing verseStates : Bool) : Bool := crossing && verseStates

def inPassage (p : Person) : Bool :=
  if p = «og» then decide ((words.drop 18).take 1 = ["עוג"]) else
  if p = «moses» then decide ((words.drop 26).take 1 = ["משה"]) else
  if p = «joshua» then decide ((words.drop 29).take 1 = ["יהושע"]) else
  if p = «lot» then decide ((words.drop 34).take 1 = ["לוט"]) else
  false

theorem textualCase (c s o : Nat) :
    (inPassage «og» = true ∧
     inPassage «moses» = true ∧
     inPassage «joshua» = true ∧
     inPassage «lot» = true ∧
     (words.drop 15).take 8 = ["ואבן", "שבקש", "לזרוק", "עוג", "מלך", "הבשן", "על", "ישראל"]) ∧
    (c = 3 → s = 3 → o = 2 → miracleSites c s o = 8) := by
  refine ⟨by decide, ?_⟩
  unfold miracleSites
  omega

theorem consequence (c v : Bool) :
    (inPassage «og» = true ∧
     inPassage «moses» = true ∧
     inPassage «joshua» = true ∧
     inPassage «lot» = true ∧
     (words.drop 54).take 6 = ["ויבאו", "בני", "ישראל", "בתוך", "הים", "ביבשה"]) ∧
    (explicitMiracle c v = true ↔ c = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases v <;> decide

end Talmud.PlacesOfMiraclesFromTheSeaToJericho
