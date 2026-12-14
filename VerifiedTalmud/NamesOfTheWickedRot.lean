import VerifiedTalmud.Catalog
/-! 38b:4–6. Rabbi Elazar: their names are not given to others. Ravina objects from Doeg ben Yosef, a name still used, whom the catalog lacks. The flags mark a wicked man and Ravina’s counter-case. Rabbi Elazar: the righteous is blessed for his own deeds, the wicked cursed for his and his fellows’. Jeremiah’s lament for the measured child is in the middle paragraph. -/
namespace Talmud.NamesOfTheWickedRot
open Catalog

def paragraph4 : List String := ["מאי", "ושם", "רשעים", "ירקב", "אמר", "ר'", "אלעזר", "רקביבות", "תעלה", "בשמותן", "דלא", "מסקינן", "בשמייהו", "מתיב", "רבינא", "מעשה", "בדואג", "בן", "יוסף", "שהניחו", "[אביו]", "בן", "קטן", "לאמו", "בכל", "יום", "היתה", "אמו", "מודדתו", "בטפחים", "ונותנת", "משקלו", "של", "זהב", "לבית", "המקדש", "וכשגבר", "אויב", "טבחתו", "ואכלתו"]
def paragraph5 : List String := ["ועליה", "קונן", "ירמיה", "(איכה", "ב,", "כ)", "אם", "תאכלנה", "נשים", "פרים", "עוללי", "טפוחים", "משיבה", "רוח", "הקדש", "ואומרת", "אם", "יהרג", "במקדש", "ה'", "כהן", "ונביא", "חזי", "מאי", "סליק", "ביה"]
def paragraph6 : List String := ["אמר", "ר'", "אלעזר", "צדיק", "מעצמו", "ורשע", "מחבירו", "צדיק", "מעצמו", "דכתיב", "זכר", "צדיק", "לברכה", "ורשע", "מחבירו", "דכתיב", "ושם", "רשעים", "ירקב"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev nameUsed (wicked stillUsedLikeDoeg : Bool) := !wicked || stillUsedLikeDoeg
abbrev cursedFor (wicked : Bool) (ownActs peersActs : Nat) : Nat := if wicked then ownActs + peersActs else ownActs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 1 = ["אלעזר"]) else
  if p = «ravina-(i)» then decide ((words.drop 14).take 1 = ["רבינא"]) else
  if p = «jeremiah» then decide ((words.drop 42).take 1 = ["ירמיה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «jeremiah» = true ∧
     (words.drop 7).take 6 = ["רקביבות", "תעלה", "בשמותן", "דלא", "מסקינן", "בשמייהו"]) ∧
    (nameUsed true false = false ∧ nameUsed false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «jeremiah» = true ∧
     (words.drop 69).take 4 = ["צדיק", "מעצמו", "ורשע", "מחבירו"]) ∧
    (cursedFor false a b = a ∧ cursedFor true a b = a + b) := by
  refine ⟨by decide, ?_⟩
  simp [cursedFor] <;> (try split) <;> omega

end Talmud.NamesOfTheWickedRot
