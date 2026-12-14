import VerifiedTalmud.Catalog
/-! 74a:9–10. A true flag marks one who still lacks atonement and a false flag an acute mourner. The catalog files Rabbi Yosef the Babylonian under Issi ben Yehuda. The rule for tithe copies the rule for the Paschal offering through the shared word. -/
namespace Talmud.MournerAndAtonementLacking
open Catalog

def paragraph9 : List String := ["ומאן", "תנא", "דפליג", "עליה", "דרבי", "עקיבא", "תנא", "דרבי", "יוסף", "הבבלי", "היא", "דתניא", "שרפת", "אונן", "ומחוסר", "כפורים", "כשרה", "רבי", "יוסף", "הבבלי", "אומר", "אונן", "כשרה", "מחוסר", "כפורים", "פסולה"]
def paragraph10 : List String := ["ואף", "ר'", "יצחק", "סבר", "ערל", "אסור", "במעשר", "דא\"ר", "יצחק", "מנין", "לערל", "שאסור", "במעשר", "נאמר", "ממנו", "במעשר", "ונאמר", "ממנו", "בפסח", "מה", "ממנו", "האמור", "בפסח", "ערל", "אסור", "בו", "אף", "ממנו", "האמור", "במעשר", "ערל", "אסור", "בו"]

def words : List String := paragraph9 ++ paragraph10
abbrev validFirst (_lacking : Bool) := true
abbrev validYosef (lacking : Bool) := !lacking
abbrev titheForbidden (pesachForbidden : Bool) := pesachForbidden

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 5).take 1 = ["עקיבא"]) else
  if p = «issi-b-yehudah» then decide ((words.drop 8).take 2 = ["יוסף", "הבבלי"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 28).take 1 = ["יצחק"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «issi-b-yehudah» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 21).take 5 = ["אונן", "כשרה", "מחוסר", "כפורים", "פסולה"]) ∧
    (validFirst l ≠ validYosef l ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «issi-b-yehudah» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 45).take 14 = ["מה", "ממנו", "האמור", "בפסח", "ערל", "אסור", "בו", "אף", "ממנו", "האמור", "במעשר", "ערל", "אסור", "בו"]) ∧
    (titheForbidden p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MournerAndAtonementLacking
