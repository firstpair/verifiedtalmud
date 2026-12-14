import VerifiedTalmud.Catalog
/-! 4b:14–15. The first flag marks that all the judges are fit, the second an erroneous ruling. “With you” means those like you. Rav Ḥisda cites Numbers 11:16; Rav Naḥman bar Yitzḥak, fearing “with you” there refers to the Divine Presence, cites “they shall bear with you” in Numbers 11:17. -/
namespace Talmud.JudgesLikeYou
open Catalog

def paragraph14 : List String := ["נאמר", "שם", "עדה", "ונאמר", "כאן", "עדה", "עד", "שיהו", "כולן", "ראוין", "להוראה:", "והתם", "מנלן", "דאמר", "רב", "חסדא", "אמר", "קרא", "(במדבר", "יא,", "טז)", "והתיצבו", "שם", "עמך", "עמך", "בדומין", "לך"]
def paragraph15 : List String := ["ואימא", "עמך", "לשכינה", "אלא", "אמר", "ר\"נ", "בר", "יצחק", "אמר", "קרא", "ונשאו", "אתך", "אתך", "בדומין", "לך:"]

def words : List String := paragraph14 ++ paragraph15
abbrev liable (allFit ruledInError : Bool) : Bool := allFit && ruledInError
abbrev verseOf (p : Person) : Nat := if p = «rav-chisda» then 16 else if p = «rav-nahman-b-yitzhak» then 17 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 13).take 3 = ["דאמר", "רב", "חסדא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 32).take 3 = ["ר\"נ", "בר", "יצחק"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 24).take 3 = ["עמך", "בדומין", "לך"]) ∧
    (liable false e = false ∧ liable true true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 35).take 4 = ["אמר", "קרא", "ונשאו", "אתך"]) ∧
    (verseOf «rav-chisda» = 16 ∧ verseOf «rav-nahman-b-yitzhak» = 17) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudgesLikeYou
