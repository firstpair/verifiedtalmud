import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 15b:14–16. The first paragraph of the span has four speakers and the second has three, counting Rabbi Elazar HaModa’i. The two flags mark the reasons of all the tannaim and of all the amoraim. -/
namespace Talmud.WhyEstherInvitedHaman
open Catalog

def paragraph14 : List String := ["ר'", "יהודה", "אומר", "כדי", "שלא", "יכירו", "בה", "שהיא", "יהודית", "ר'", "נחמיה", "אומר", "כדי", "שלא", "יאמרו", "ישראל", "אחות", "יש", "לנו", "בבית", "המלך", "ויסיחו", "דעתן", "מן", "הרחמים", "ר'", "יוסי", "אומר", "כדי", "שיהא", "מצוי", "לה", "בכל", "עת", "ר\"ש", "בן", "מנסיא", "אומר", "אולי", "ירגיש", "המקום", "ויעשה", "לנו", "נס"]
def paragraph15 : List String := ["רבי", "יהושע", "בן", "קרחה", "אומר", "אסביר", "לו", "פנים", "כדי", "שיהרג", "הוא", "והיא", "רבן", "גמליאל", "אומר", "מלך", "הפכפכן", "היה", "אמר", "רבי", "גמליאל", "עדיין", "צריכין", "אנו", "למודעי", "דתניא", "ר'", "אליעזר", "המודעי", "אומר", "קנאתו", "במלך", "קנאתו", "בשרים"]
def paragraph16 : List String := ["רבה", "אמר", "(משלי", "טז,", "יח)", "לפני", "שבר", "גאון", "אביי", "ורבא", "דאמרי", "תרוייהו", "(ירמיהו", "נא,", "לט)", "בחומם", "אשית", "את", "משתיהם", "וגו'", "אשכחיה", "רבה", "בר", "אבוה", "לאליהו", "א\"ל", "כמאן", "חזיא", "אסתר", "ועבדא", "הכי", "א\"ל", "ככולהו", "תנאי", "וככולהו", "אמוראי"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev intended (likeAllTannaim likeAllAmoraim : Bool) := likeAllTannaim && likeAllAmoraim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 3 = ["יהודה", "אומר", "כדי"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 10).take 2 = ["נחמיה", "אומר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 26).take 3 = ["יוסי", "אומר", "כדי"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 44).take 4 = ["רבי", "יהושע", "בן", "קרחה"]) else
  if p = «rabban-gamliel» then decide ((words.drop 56).take 3 = ["רבן", "גמליאל", "אומר"]) else
  if p = «rabbi-elazar-hamodai» then decide ((words.drop 71).take 3 = ["אליעזר", "המודעי", "אומר"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 78).take 2 = ["רבה", "אמר"]) else
  if p = «abaye» then decide ((words.drop 86).take 2 = ["אביי", "ורבא"]) else
  if p = «rava» then decide ((words.drop 86).take 2 = ["אביי", "ורבא"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 99).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «elijah» then decide ((words.drop 102).take 1 = ["לאליהו"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-menasya» then decide ((paragraph14.drop 34).take 3 = ["ר\"ש", "בן", "מנסיא"]) else
  if p = «ahasuerus» then decide ((paragraph15.drop 15).take 2 = ["מלך", "הפכפכן"]) else
  if p = «jeremiah» then decide ((paragraph16.drop 12).take 1 = ["(ירמיהו"]) else
  if p = «esther» then decide ((paragraph16.drop 28).take 1 = ["אסתר"]) else
  false

theorem textualCase (first second : Nat) :
    (participant «rabbi-shimon-b-menasya» = true ∧
     participant «ahasuerus» = true ∧
     participant «jeremiah» = true ∧
     participant «esther» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-elazar-hamodai» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 44).take 8 = ["רבי", "יהושע", "בן", "קרחה", "אומר", "אסביר", "לו", "פנים"]) ∧
    (first = 4 → second = 3 → first + second = 7)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t a : Bool) :
    (participant «rabbi-shimon-b-menasya» = true ∧
     participant «ahasuerus» = true ∧
     participant «jeremiah» = true ∧
     participant «esther» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-elazar-hamodai» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 110).take 4 = ["ככולהו", "תנאי", "וככולהו", "אמוראי"]) ∧
    (intended t a = true ↔ (t = true ∧ a = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> decide

end Talmud.WhyEstherInvitedHaman
