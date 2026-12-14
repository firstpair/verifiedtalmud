import VerifiedTalmud.Catalog
/-! 114a:7–9. The flags mark one who sets his own affairs aside and one who engages in the affairs of Heaven. Rabbi Shimon ben Lakish is abbreviated in the next paragraph and is not linked. The first flag marks white garments, false marking black. The second marks that he merits. White without merit is a groom among mourners; black with merit is a mourner among grooms. -/
namespace Talmud.ScholarsWhoBuildTheWorld
open Catalog

def paragraph7 : List String := ["מאי", "בנאין", "אמר", "רבי", "יוחנן", "אלו", "תלמידי", "חכמים", "שעוסקין", "בבנינו", "של", "עולם", "כל", "ימיהן", "ואמר", "רבי", "יוחנן", "איזהו", "תלמיד", "חכם", "שמחזירין", "לו", "אבידה", "בטביעות", "העין", "זה", "המקפיד", "על", "חלוקו", "להופכו", "ואמר", "רבי", "יוחנן", "איזהו", "ת\"ח", "שממנין", "אותו", "פרנס", "על", "הציבור", "זה", "ששואלין", "אותו", "דבר", "הלכה", "בכל", "מקום", "ואומר", "ואפי'", "במסכת", "כלה"]
def paragraph8 : List String := ["ואמר", "רבי", "יוחנן", "איזהו", "ת\"ח", "שבני", "עירו", "מצווין", "לעשות", "לו", "מלאכתו", "זה", "שמניח", "חפצו", "ועוסק", "בחפצי", "שמים", "והנ\"מ", "למיטרח", "בריפתיה", "ואמר", "רבי", "יוחנן", "איזהו", "תלמיד", "חכם", "כל", "ששואלין", "אותו", "הלכה", "בכל", "מקום", "ואומרה", "למאי", "נפקא", "מינה", "למנוייה", "פרנס", "על", "הציבור", "אי", "בחדא", "מסכתא", "באתריה", "אי", "בכוליה", "תנויה", "בריש", "מתיבתא"]
def paragraph9 : List String := ["ר'", "שמעון", "ב\"ל", "אמר", "אלו", "כלים", "האוליירין", "הבאין", "ממדינת", "הים", "למימרא", "דחיורי", "נינהו", "והאמר", "להו", "רבי", "ינאי", "לבניו", "בני", "אל", "תקברוני", "לא", "בכלים", "לבנים", "ולא", "בכלים", "שחורים", "לבנים", "שמא", "לא", "אזכה", "ואהיה", "כחתן", "בין", "אבלים", "שחורים", "שמא", "אזכה", "ואהיה", "כאבל", "בין", "חתנים", "אלא", "בכלים", "האוליירין", "הבאין", "ממדינת", "הים", "אלמא", "סומקי", "נינהו", "לא", "קשיא", "הא", "בגלימי", "הא", "בלבושי:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev townWorksForHim (setsOwnAside engagedInHeaven : Bool) := setsOwnAside && engagedInHeaven
abbrev outOfPlace (whiteGarments merits : Bool) := whiteGarments != merits

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 4 = ["אמר", "רבי", "יוחנן", "אלו"]) else
  if p = «rabbi-yannai» then decide ((words.drop 115).take 3 = ["רבי", "ינאי", "לבניו"]) else
  false

theorem textualCase (s e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 62).take 6 = ["זה", "שמניח", "חפצו", "ועוסק", "בחפצי", "שמים"]) ∧
    (townWorksForHim s e = true ↔ (s = true ∧ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

theorem consequence (w m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 127).take 15 = ["לבנים", "שמא", "לא", "אזכה", "ואהיה", "כחתן", "בין", "אבלים", "שחורים", "שמא", "אזכה", "ואהיה", "כאבל", "בין", "חתנים"]) ∧
    (outOfPlace w m = true ↔ w ≠ m) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases m <;> decide

end Talmud.ScholarsWhoBuildTheWorld
