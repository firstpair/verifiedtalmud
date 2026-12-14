import VerifiedTalmud.Catalog
/-! 55a:9–10. The flags mark that the men kept the whole Torah and that they did not protest the princes. Read “those sanctified to Me”: punishment begins with them. n counts the angels: three of anger (Fury, Wrath, Rage) and three of destruction (Destroyer, Breaker, Annihilator). -/
namespace Talmud.BeginWithThoseSanctified
open Catalog

def paragraph9 : List String := ["והיינו", "דכתיב", "(יחזקאל", "ט,", "ו)", "זקן", "בחור", "ובתולה", "טף", "ונשים", "תהרגו", "למשחית", "ועל", "כל", "איש", "אשר", "עליו", "התיו", "אל", "תגשו", "וממקדשי", "תחלו", "וכתיב", "ויחלו", "באנשים", "הזקנים", "אשר", "לפני", "הבית", "תני", "רב", "יוסף", "אל", "תקרי", "מקדשי", "אלא", "מקודשי", "אלו", "בני", "אדם", "שקיימו", "את", "התורה", "כולה", "מאלף", "ועד", "תיו", "ומיד", "(יחזקאל", "ט,", "ב)", "והנה", "ששה", "אנשים", "באים", "מדרך", "שער", "העליון", "אשר", "מפנה", "צפונה", "ואיש", "כלי", "מפצו", "בידו", "ואיש", "אחד", "בתוכם", "לבוש", "הבדים", "וקסת", "הסופר", "במתניו", "ויבאו", "ויעמדו", "אצל", "מזבח", "הנחושת"]
def paragraph10 : List String := ["מזבח", "הנחושת", "מי", "הוה", "אמר", "להו", "הקב\"ה", "התחילו", "ממקום", "שאומרים", "שירה", "לפני", "ומאן", "נינהו", "ששה", "אנשים", "א\"ר", "חסדא", "קצף", "אף", "וחימה", "ומשחית", "ומשבר", "ומכלה"]

def words : List String := paragraph9 ++ paragraph10
abbrev beginWith (keptWholeTorah didNotProtest : Bool) : Bool := keptWholeTorah && didNotProtest
abbrev destroyingAngels : Nat := 6

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 29).take 4 = ["תני", "רב", "יוסף", "אל"]) else
  if p = «rav-chisda» then decide ((words.drop 94).take 3 = ["א\"ר", "חסדא", "קצף"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 37).take 7 = ["אלו", "בני", "אדם", "שקיימו", "את", "התורה", "כולה"]) ∧
    (beginWith true true = true ∧ beginWith k false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (n : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 96).take 6 = ["קצף", "אף", "וחימה", "ומשחית", "ומשבר", "ומכלה"]) ∧
    (n = 3 + 3 → n = destroyingAngels) := by
  refine ⟨by decide, ?_⟩
  unfold destroyingAngels
  omega

end Talmud.BeginWithThoseSanctified
