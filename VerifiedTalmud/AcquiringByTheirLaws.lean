import VerifiedTalmud.Catalog
/-! 13a:13. The first flag says the Jew is the owner after the sale; the second that the money was paid. By their laws money acquires without pulling. The report is Rabbi Yitzḥak bar Naḥmani’s, from Reish Lakish in the name of Rabbi Oshaya. The gentile acquires it with money, so the Jew no longer owns it and it is exempt. -/
namespace Talmud.AcquiringByTheirLaws
open Catalog

def words : List String := ["אמר", "ר'", "יצחק", "בר", "נחמני", "אמר", "ריש", "לקיש", "משום", "ר'", "אושעיא", "ישראל", "שנתן", "מעות", "לעובד", "כוכבים", "בבהמתו", "בדיניהם", "אע\"פ", "שלא", "משך", "קנה", "וחייבת", "בבכורה", "ועובד", "כוכבים", "שנתן", "מעות", "לישראל", "בבהמתו", "בדיניהם", "אע\"פ", "שלא", "משך", "קנה", "ופטור", "מן", "הבכורה"]

abbrev firstbornDue (jewOwnsAfter paidMoney : Bool) := jewOwnsAfter && paidMoney

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 3 = ["אמר", "ריש", "לקיש"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 10).take 2 = ["אושעיא", "ישראל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 19).take 5 = ["שלא", "משך", "קנה", "וחייבת", "בבכורה"]) ∧
    (firstbornDue true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (o p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 32).take 6 = ["שלא", "משך", "קנה", "ופטור", "מן", "הבכורה"]) ∧
    (firstbornDue false p = false ∧ (firstbornDue o p = true → o = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases p <;> decide

end Talmud.AcquiringByTheirLaws
