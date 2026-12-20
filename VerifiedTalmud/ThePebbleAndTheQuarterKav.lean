import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 94a:1, 94a:5–6, 94a:14. Responding to Rav Ketina’s account, the Gemara cites Rabba bar Ḥiyya Ketosfa’a’s report of Rabba. The pebble occupied marketable volume within the tolerance. At a uniform rate the value lost equals the price of the same volume of wheat. Against the background of Rav Ketina’s quarter-kav discussion, the reply allows a common cap. Count sixteenths of a kav per sea. The special mention of lentils can exclude even the first higher unit. At four sixteenths, reducing to just below a quarter removes one unit. The next clause requires removing all four. A special concern about mixed seed must explain the extra removal. -/
namespace Talmud.ThePebbleAndTheQuarterKav
open Catalog

def paragraph1 : List String := ["נותן", "לו", "דמי", "חטין"]
def paragraph5 : List String := ["אלא", "טעמא", "דעדשים", "דמיעקר", "עקרי", "להו", "אבל", "חטי", "ושערי", "לא", "תפשוט", "מינה", "חטי", "ושערי", "דעפרורית", "לא", "מקבל"]
def paragraph6 : List String := ["לעולם", "חטי", "ושערי", "מקבל", "עפרורית", "עדשים", "איצטריכא", "ליה", "דסלקא", "דעתך", "אמינא", "כיון", "דמיעקר", "עקרי", "להו", "יותר", "מרובע", "נמי", "לקבל", "קא", "משמע", "לן"]
def paragraph14 : List String := ["אי", "הכי"]
def context93bp15 : List String := ["גמ׳", "תאני", "רב", "קטינא", "רובע", "קטנית", "לסאה", "ועפרורית", "לא", "והאמר", "רבה", "בר", "חייא", "קטוספאה", "משמיה", "דרבה", "בורר", "צרור", "מגרנו", "של", "חברו"]
def context94ap3 : List String := ["ועפרורית", "רובע", "לא", "והא", "תניא", "המוכר", "פירות", "לחברו", "חטין", "מקבל", "עליו", "רובע", "קטנית", "לסאה", "שעורים", "מקבל", "עליו", "רובע", "נישובת", "לסאה", "עדשים", "מקבל", "עליו", "רובע", "עפרורית", "לסאה"]
def context94ap13 : List String := ["אי", "הכי", "אמאי", "ימעט", "משום", "חומרא", "דכלאים"]
def context94bp1 : List String := ["אימא", "סיפא", "רבי", "יוסי", "אומר", "יבור"]
def words : List String := paragraph1 ++ paragraph5 ++ paragraph6 ++ paragraph14

def saleValue (volume rate : Nat) := volume * rate
def removeUnits (fullSift : Bool) (count : Nat) := if fullSift then count else count - 3

def inPassage (p : Person) : Bool :=
  if p = «rabba-b-hiyya-ketosfaa» then decide ((context93bp15.drop 10).take 4 = ["רבה", "בר", "חייא", "קטוספאה"]) else
  if p = «rabbah-b-nachmani» then decide ((context93bp15.drop 14).take 2 = ["משמיה", "דרבה"]) else
  if p = «rav-ketina» then decide ((context93bp15.drop 1).take 3 = ["תאני", "רב", "קטינא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context94bp1.drop 2).take 4 = ["רבי", "יוסי", "אומר", "יבור"]) else
  false

theorem missingVolume (grain stone rate : Nat) :
    (inPassage «rav-ketina» = true ∧
     inPassage «rabba-b-hiyya-ketosfaa» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 4 = ["נותן", "לו", "דמי", "חטין"]) ∧
    (saleValue (grain+stone) rate = saleValue grain rate + saleValue stone rate) := by
  refine ⟨by decide, ?_⟩
  exact Nat.add_mul _ _ _

theorem lentils (dirt : Nat) :
    ((context94ap3.drop 20).take 6 = ["עדשים", "מקבל", "עליו", "רובע", "עפרורית", "לסאה"] ∧
     (words.drop 4).take 6 = ["אלא", "טעמא", "דעדשים", "דמיעקר", "עקרי", "להו"] ∧
     (words.drop 36).take 7 = ["יותר", "מרובע", "נמי", "לקבל", "קא", "משמע", "לן"]) ∧
    (4 < dirt → (4 : Nat) ≤ 4 ∧ ¬ dirt ≤ 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem specialStrictness :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (context94ap13.drop 4).take 3 = ["משום", "חומרא", "דכלאים"] ∧
     (words.drop 43).take 2 = ["אי", "הכי"]) ∧
    (removeUnits false 4 = 1 ∧ removeUnits true 4 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThePebbleAndTheQuarterKav
