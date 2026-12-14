import VerifiedTalmud.Catalog
/-! 29a:4–6. Rabbi Zeira: as a hind is dear to its mate each time as the first, so Esther was dear to Ahasuerus each time as the first. Rabbi Asi likens her to the dawn, the end of all miracles. Rabbi Binyamin bar Yefet citing Rabbi Elazar: as the hind’s antlers branch as they grow, so the righteous are answered as long as they increase their prayer. -/
namespace Talmud.EstherTheDawnOfMiracles
open Catalog

def paragraph4 : List String := ["א\"ר", "זירא", "למה", "נמשלה", "אסתר", "לאילה", "לומר", "לך", "מה", "אילה", "רחמה", "צר", "וחביבה", "על", "בעלה", "כל", "שעה", "ושעה", "כשעה", "ראשונה", "אף", "אסתר", "היתה", "חביבה", "על", "אחשורוש", "כל", "שעה", "ושעה", "כשעה", "ראשונה", "א\"ר", "אסי", "למה", "נמשלה", "אסתר", "לשחר", "לומר", "לך", "מה", "שחר", "סוף", "כל", "הלילה", "אף", "אסתר", "סוף", "כל", "הנסים"]
def paragraph5 : List String := ["והא", "איכא", "חנוכה", "ניתנה", "לכתוב", "קא", "אמרינן", "הניחא", "למאן", "דאמר", "אסתר", "ניתנה", "לכתוב", "אלא", "למאן", "דאמר", "אסתר", "לא", "ניתנה", "לכתוב", "מאי", "איכא", "למימר"]
def paragraph6 : List String := ["מוקים", "לה", "כר'", "בנימין", "בר", "יפת", "אמר", "ר'", "אלעזר", "דאמר", "רבי", "בנימין", "בר", "יפת", "אמר", "רבי", "אלעזר", "למה", "נמשלו", "תפלתן", "של", "צדיקים", "כאילת", "לומר", "לך", "מה", "אילה", "זו", "כל", "זמן", "שמגדלת", "קרניה", "מפצילות", "אף", "צדיקים", "כל", "זמן", "שמרבין", "בתפלה", "תפלתן", "נשמעת"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev belovedTo (p : Person) : Option Person := if p = «esther» then some «ahasuerus» else none
abbrev heard (prayers before : Nat) : Prop := prayers > before

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["זירא", "למה"]) else
  if p = «esther» then decide ((words.drop 3).take 3 = ["נמשלה", "אסתר", "לאילה"]) else
  if p = «ahasuerus» then decide ((words.drop 24).take 2 = ["על", "אחשורוש"]) else
  if p = «rabbi-assi» then decide ((words.drop 32).take 2 = ["אסי", "למה"]) else
  if p = «rebbi-benjamin-bar-jephet» then decide ((words.drop 82).take 4 = ["רבי", "בנימין", "בר", "יפת"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 86).take 4 = ["אמר", "רבי", "אלעזר", "למה"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «esther» = true ∧
     inPassage «ahasuerus» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rebbi-benjamin-bar-jephet» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 20).take 6 = ["אף", "אסתר", "היתה", "חביבה", "על", "אחשורוש"]) ∧
    (belovedTo «esther» = some «ahasuerus» ∧ belovedTo «ahasuerus» = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «esther» = true ∧
     inPassage «ahasuerus» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rebbi-benjamin-bar-jephet» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 107).take 6 = ["כל", "זמן", "שמרבין", "בתפלה", "תפלתן", "נשמעת"]) ∧
    (heard (n + 1) n) := by
  refine ⟨by decide, ?_⟩
  unfold heard
  omega

end Talmud.EstherTheDawnOfMiracles
