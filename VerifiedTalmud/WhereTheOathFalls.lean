import VerifiedTalmud.Catalog
/-! 4a:1, 4a:18, 4a:19. One witness points to the sum he attests. Under Rabbi Ḥiyya’s comparison the pair establishes payment of one part and the oath concerns the balance. Rav Pappa next turns to extension of an oath. Assume a bounded established sum. Rav Sheshet calls it rabbinic. Rabbi Ḥiyya’s reply needs the further premise that a rabbinic oath must have a Torah counterpart. Compare the two positions on the existence of that analogue. The creditor claims five. A document using the plural fixes a minimum of two. The objection contrasts Rabbi Shimon ben Elazar’s oath on a third coin with Rabbi Akiva’s treatment as returning a lost object. -/
namespace Talmud.WhereTheOathFalls
open Catalog

def paragraph1 : List String := ["תאמר", "בעדים", "שעל", "מה", "שכפר", "הוא", "נשבע"]
def paragraph18 : List String := ["ואידך", "אין", "תקנת", "חכמים", "היא", "ומיהו", "אי", "אמרת", "בשלמא", "מדאורייתא", "הילך", "חייב", "מתקני", "רבנן", "שבועה", "כעין", "דאורייתא", "אלא", "אי", "אמרת", "מדאורייתא", "הילך", "פטור", "מתקני", "רבנן", "שבועה", "דליתא", "דכוותה", "בדאורייתא"]
def paragraph19 : List String := ["מיתיבי"]
def context4ap2 : List String := ["אלא", "אמר", "רב", "פפא", "אתי", "מגלגול", "שבועה", "דעד", "אחד"]
def context4ap12 : List String := ["אלא", "כי", "איתמר", "ותנא", "תונא", "אאידך", "דרבי", "חייא", "איתמר", "דאמר", "ר'", "חייא", "מנה", "לי", "בידך", "והלה", "אומר", "אין", "לך", "בידי", "אלא", "נ'", "זוז", "והילך", "חייב"]
def context4ap16 : List String := ["ורב", "ששת", "אמר", "הילך", "פטור", "מ\"ט", "כיון", "דאמר", "ליה", "הילך", "הני", "זוזי", "דקא", "מודי", "בגוייהו", "כמאן", "דנקיט", "להו", "מלוה", "דמי", "באינך", "חמשים", "הא", "לא", "מודי", "הלכך", "ליכא", "הודאת", "מקצת", "הטענה"]
def context4bp1 : List String := ["סלעים", "דינרין", "מלוה", "אומר", "חמש", "ולוה", "אומר", "שלש", "ר\"ש", "בן", "אלעזר", "אומר", "הואיל", "והודה", "מקצת", "הטענה", "ישבע", "ר\"ע", "אומר", "אינו", "אלא", "כמשיב", "אבידה", "ופטור"]
def context3bp14 : List String := ["מה", "לעד", "אחד", "שכן", "על", "מה", "שהוא", "מעיד", "הוא", "נשבע"]
def context4bp2 : List String := ["קתני", "מיהת", "רשב\"א", "אומר", "הואיל", "והודה", "מקצת", "הטענה", "ישבע", "טעמא", "דאמר", "שלש", "הא", "שתים", "פטור", "והאי", "שטר", "דקמודי", "ביה", "הילך", "הוא", "וש\"מ", "הילך", "פטור"]
def words : List String := paragraph1 ++ paragraph18 ++ paragraph19

def swornPortion (single : Bool) (claim proven : Nat) :=
  if single then proven else claim - proven
def oathAllowed (requiresAnalogue analogous : Bool) := !requiresAnalogue || analogous
def excessOverPlural (admitted : Nat) := admitted - 2

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context4ap2.drop 1).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rabbi-chiyya» then decide ((context4ap12.drop 6).take 2 = ["דרבי", "חייא"]) else
  if p = «rav-sheshet» then decide ((context4ap16.drop 0).take 3 = ["ורב", "ששת", "אמר"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((context4bp1.drop 8).take 3 = ["ר\"ש", "בן", "אלעזר"]) else
  if p = «rabbi-akiva» then decide ((context4bp1.drop 17).take 2 = ["ר\"ע", "אומר"]) else
  false

theorem differentParts (total established : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (context3bp14.drop 0).take 10 = ["מה", "לעד", "אחד", "שכן", "על", "מה", "שהוא", "מעיד", "הוא", "נשבע"] ∧
     (words.drop 0).take 7 = ["תאמר", "בעדים", "שעל", "מה", "שכפר", "הוא", "נשבע"]) ∧
    (established ≤ total → (swornPortion true total established = swornPortion false total established ↔ 2*established = total)) := by
  refine ⟨by decide, ?_⟩
  simp [swornPortion] <;> omega

theorem analogue (requireModel : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 19).take 5 = ["מתקני", "רבנן", "שבועה", "כעין", "דאורייתא"] ∧
     (words.drop 30).take 6 = ["מתקני", "רבנן", "שבועה", "דליתא", "דכוותה", "בדאורייתא"]) ∧
    (oathAllowed requireModel true ≠ oathAllowed requireModel false ↔ requireModel = true) := by
  refine ⟨by decide, ?_⟩
  cases requireModel <;> decide

theorem fiveAndThree :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (context4bp2.drop 9).take 6 = ["טעמא", "דאמר", "שלש", "הא", "שתים", "פטור"] ∧
     (words.drop 36).take 1 = ["מיתיבי"]) ∧
    (excessOverPlural 3 = 1 ∧ excessOverPlural 2 = 0 ∧ 5-3 = 2 ∧ 5-2 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhereTheOathFalls
