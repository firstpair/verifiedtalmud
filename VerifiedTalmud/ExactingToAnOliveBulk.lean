import VerifiedTalmud.Catalog
/-! 20b:15. The flags mark that the eater is sated and that he ate an olive-bulk. The verse obliges a sated eater; Israel are exacting with themselves and bless even after an olive-bulk or an egg-bulk. The flags mark that the Torah requires the act and that Israel are exacting about it. Rav Avira, citing Rabbi Ami or Rabbi Asi, explains the favor as an answer to strictness beyond what the verse requires. -/
namespace Talmud.ExactingToAnOliveBulk
open Catalog

def words : List String := ["דרש", "רב", "עוירא", "זמנין", "אמר", "לה", "משמיה", "דר'", "אמי", "וזמנין", "אמר", "לה", "משמיה", "דר'", "אסי", "אמרו", "מלאכי", "השרת", "לפני", "הקב\"ה", "רבש\"ע", "כתוב", "בתורתך", "(דברים", "י,", "יז)", "אשר", "לא", "ישא", "פנים", "ולא", "יקח", "שחד", "והלא", "אתה", "נושא", "פנים", "לישראל", "דכתיב", "(במדבר", "ו,", "כו)", "ישא", "ה'", "פניו", "אליך", "אמר", "להם", "וכי", "לא", "אשא", "פנים", "לישראל", "שכתבתי", "להם", "בתורה", "(דברים", "ח,", "י)", "ואכלת", "ושבעת", "וברכת", "את", "ה'", "אלהיך", "והם", "מדקדקים", "[על]", "עצמם", "עד", "כזית", "ועד", "כביצה:"]

abbrev mustBless (sated ateOliveBulk : Bool) : Bool := sated || ateOliveBulk
abbrev showsFavor (torahRequires exacting : Bool) : Bool := exacting && !torahRequires

def inPassage (p : Person) : Bool :=
  if p = «rav-avira» then decide ((words.drop 0).take 3 = ["דרש", "רב", "עוירא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 6).take 3 = ["משמיה", "דר'", "אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 12).take 3 = ["משמיה", "דר'", "אסי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-avira» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 59).take 3 = ["ואכלת", "ושבעת", "וברכת"]) ∧
    (mustBless true o = true ∧ mustBless false true = true ∧ mustBless false false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (t e : Bool) :
    (inPassage «rav-avira» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 65).take 2 = ["והם", "מדקדקים"]) ∧
    (showsFavor false true = true ∧ (showsFavor t e = true → e = true ∧ t = false)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases e <;> decide

end Talmud.ExactingToAnOliveBulk
