import VerifiedTalmud.Catalog
/-! 91a:13. Encoding generations by successive natural numbers, the four sons in Rav’s report through Rav Ḥanan share a generation, even though two are identified indirectly. The explicit reference to Naomi’s father places Naomi two generations below Nahshon and one below both Elimelech and Salmon. -/
namespace Talmud.DescendantsOfNahshon
open Catalog

def words : List String := ["(סי'", "מלך", "אברהם", "עשר", "שנים", "שנפטר", "נתנשא", "לבדו)", "אמר", "רב", "חנן", "בר", "רבא", "אמר", "רב", "אלימלך", "ושלמון", "ופלוני", "אלמוני", "ואבי", "נעמי", "כולן", "בני", "נחשון", "בן", "עמינדב", "הן", "מאי", "קמ\"ל", "שאפי'", "מי", "שיש", "לו", "זכות", "אבות", "אינה", "עומדת", "לו", "בשעה", "שיוצא", "מארץ", "לחוצה", "לארץ"]

def sons (e s u f n : Nat) := e = n+1 ∧ s = n+1 ∧ u = n+1 ∧ f = n+1

def inPassage (p : Person) : Bool :=
  if p = «rav-hanan-b-rabbah» then decide ((words.drop 9).take 4 = ["רב", "חנן", "בר", "רבא"]) else
  if p = «rav» then decide ((words.drop 13).take 3 = ["אמר", "רב", "אלימלך"]) else
  if p = «nachshon-ben-aminadav» then decide ((words.drop 23).take 3 = ["נחשון", "בן", "עמינדב"]) else
  if p = «elimelekh1» then decide ((words.drop 15).take 1 = ["אלימלך"]) else
  if p = «salmon» then decide ((words.drop 16).take 1 = ["ושלמון"]) else
  if p = «naomi» then decide ((words.drop 20).take 1 = ["נעמי"]) else
  false

theorem textualCase (e s u f n : Nat) :
    (inPassage «rav-hanan-b-rabbah» = true ∧
     inPassage «rav» = true ∧
     inPassage «nachshon-ben-aminadav» = true ∧
     inPassage «elimelekh1» = true ∧
     inPassage «salmon» = true ∧
     inPassage «naomi» = true ∧
     (words.drop 15).take 12 = ["אלימלך", "ושלמון", "ופלוני", "אלמוני", "ואבי", "נעמי", "כולן", "בני", "נחשון", "בן", "עמינדב", "הן"]) ∧
    (sons e s u f n → e = s ∧ s = u ∧ u = f) := by
  refine ⟨by decide, ?_⟩
  unfold sons
  omega

theorem consequence (e s u f n m : Nat) :
    (inPassage «rav-hanan-b-rabbah» = true ∧
     inPassage «rav» = true ∧
     inPassage «nachshon-ben-aminadav» = true ∧
     inPassage «elimelekh1» = true ∧
     inPassage «salmon» = true ∧
     inPassage «naomi» = true ∧
     (words.drop 19).take 8 = ["ואבי", "נעמי", "כולן", "בני", "נחשון", "בן", "עמינדב", "הן"]) ∧
    (sons e s u f n → m = f+1 → m = n+2 ∧ m = e+1 ∧ m = s+1) := by
  refine ⟨by decide, ?_⟩
  unfold sons
  omega

end Talmud.DescendantsOfNahshon
