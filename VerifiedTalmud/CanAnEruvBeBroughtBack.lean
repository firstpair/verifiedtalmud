import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 34a:1–2, 34a:3–4, 34a:7. Rabbi Zeira replies to Rav bar Shabba’s example by guarding the case of a Festival after Shabbat. That safeguard removes reliance on hypothetical transport. Take Rabbi Yirmeya’s nailed tower, excluding tilt and other means of access. Placement in the upper zone then favors only the one resting above. Under the private-domain hypothesis extend the same status downwards. A hundred cubits and any other depth give the same result. -/
namespace Talmud.CanAnEruvBeBroughtBack
open Catalog

def paragraph1 : List String := ["אמאי", "נימא", "כיון", "דאי", "בעי", "אמטויי", "מצי", "ממטי", "ליה", "אע\"ג", "דלא", "אמטייה", "כמאן", "דאמטייה", "דמי"]
def paragraph2 : List String := ["א\"ר", "זירא", "גזירה", "משום", "י\"ט", "שחל", "להיות", "אחר", "שבת"]
def paragraph3 : List String := ["איתיביה", "נתכוון", "לשבות", "ברה\"ר", "והניח", "עירובו", "בכותל", "למטה", "מעשרה", "טפחים", "עירובו", "עירוב", "למעלה", "מי'", "טפחים", "אין", "עירובו", "עירוב", "נתכוון", "לשבות", "בראש", "השובך", "או", "בראש", "המגדל", "למעלה", "מי'", "טפחים", "עירובו", "עירוב", "למטה", "מי'", "טפחים", "אין", "עירובו", "עירוב"]
def paragraph4 : List String := ["ואמאי", "הכי", "נמי", "נימא", "הואיל", "ויכול", "לנטותו", "ולהביאו", "לתוך", "עשרה", "א\"ר", "ירמיה", "הכא", "במגדל", "מסומר", "עסקינן"]
def paragraph7 : List String := ["נתנו", "בבור", "אפילו", "עמוק", "מאה", "אמה", "וכו':", "האי", "בור", "דקאי", "היכא", "אילימא", "דקאי", "ברשות", "היחיד"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph7
def context33bp9 : List String := ["יתיב", "רב", "פפא", "וקא", "אמר", "להא", "שמעתא", "איתיביה", "רב", "בר", "שבא", "לרב", "פפא", "כיצד", "הוא", "עושה", "מוליכו", "בראשון", "ומחשיך", "עליו", "ונוטלו", "ובא", "לו", "בשני", "מחשיך", "עליו", "ואוכלו", "ובא", "לו"]
def context34ap2 : List String := ["א\"ר", "זירא", "גזירה", "משום", "י\"ט", "שחל", "להיות", "אחר", "שבת"]
def context34ap4 : List String := ["ואמאי", "הכי", "נמי", "נימא", "הואיל", "ויכול", "לנטותו", "ולהביאו", "לתוך", "עשרה", "א\"ר", "ירמיה", "הכא", "במגדל", "מסומר", "עסקינן"]
def context34bp1 : List String := ["פשיטא", "רה\"י", "עולה", "עד", "לרקיע", "וכי", "היכי", "דסלקא", "לעיל", "ה\"נ", "דנחתא", "לתחת", "ואלא", "דקאי", "ברשות", "הרבים"]
def effective (brought could decree : Bool) := brought || (could && !decree)
def sameZone (atTop above canTilt : Bool) := (atTop == above) || canTilt
def insidePit (privateDomain : Bool) (_depth : Nat) := privateDomain
def inPassage (p : Person) : Bool :=
  if p = «rav-bar-sheva» then decide ((context33bp9.drop 7).take 6 = ["איתיביה", "רב", "בר", "שבא", "לרב", "פפא"]) else
  if p = «rav-pappa» then decide ((context33bp9.drop 0).take 3 = ["יתיב", "רב", "פפא"]) else
  if p = «rav-zera» then decide ((context34ap2.drop 0).take 2 = ["א\"ר", "זירא"]) else
  if p = «rabbi-yirmeyah» then decide ((context34ap4.drop 10).take 2 = ["א\"ר", "ירמיה"]) else
  false

theorem actualTransport  :
    (inPassage «rav-bar-sheva» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 12).take 3 = ["כמאן", "דאמטייה", "דמי"] ∧
     (words.drop 17).take 7 = ["גזירה", "משום", "י\"ט", "שחל", "להיות", "אחר", "שבת"]) ∧
    (effective false true false ≠ effective false true true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem fixedTower (high : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 42).take 4 = ["נתכוון", "לשבות", "בראש", "השובך"] ∧
     (words.drop 73).take 3 = ["במגדל", "מסומר", "עסקינן"]) ∧
    (sameZone true high false = high ∧ sameZone false high false = !high) := by
  refine ⟨by decide, ?_⟩
  cases high <;> decide

theorem vertical (d : Nat) :
    ((words.drop 87).take 4 = ["אילימא", "דקאי", "ברשות", "היחיד"]) ∧
    (((context34bp1.drop 0).take 5 = ["פשיטא", "רה\"י", "עולה", "עד", "לרקיע"]) ∧ (insidePit true d = insidePit true 100 ∧ insidePit true d = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,rfl⟩

end Talmud.CanAnEruvBeBroughtBack
