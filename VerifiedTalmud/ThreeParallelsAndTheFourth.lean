import VerifiedTalmud.Catalog
/-! 9a:12. Count incoming and outgoing agency as one topic. The Samaritan witness exception and the exclusion from the general validation of foreign court documents complete three distinct topics. The continuation adds the power to retract in both instructions before delivery. It adds a single topic with no change to any of the three common comparisons. -/
namespace Talmud.ThreeParallelsAndTheFourth
open Catalog

def words : List String := ["אחד", "גיטי", "נשים", "ואחד", "שיחרורי", "עבדים:", "תנו", "רבנן", "בשלשה", "דרכים", "שוו", "גיטי", "נשים", "לשיחרורי", "עבדים", "שוו", "למוליך", "ולמביא", "וכל", "גט", "שיש", "עליו", "עד", "כותי", "פסול", "חוץ", "מגיטי", "נשים", "ושחרורי", "עבדים", "וכל", "השטרות"]
def context9bp1 : List String := ["העולים", "בערכאות", "של", "עובדי", "כוכבים", "אע\"פ", "שחותמיהן", "עובדי", "כוכבים", "כשירין", "חוץ", "מגיטי", "נשים", "ושחרורי", "עבדים", "וכדברי", "ר\"מ", "בארבעה", "האומר", "תן", "גט", "זה", "לאשתי", "ושטר", "שחרור", "זה", "לעבדי", "רצה", "לחזור", "בשניהם", "יחזור", "דברי", "ר\"מ"]


inductive Issue where
  | delivery | samaritan | courts | retraction
  deriving DecidableEq
open Issue
def shared (includeRevocation : Bool) :=
  [delivery,samaritan,courts] ++ if includeRevocation then [retraction] else []

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context9bp1.drop 15).take 3 = ["וכדברי", "ר\"מ", "בארבעה"]) else
  false

theorem three :
    ((context9bp1.drop 9).take 6 = ["כשירין", "חוץ", "מגיטי", "נשים", "ושחרורי", "עבדים"] ∧
     (words.drop 8).take 3 = ["בשלשה", "דרכים", "שוו"] ∧
     (words.drop 15).take 3 = ["שוו", "למוליך", "ולמביא"] ∧
     (words.drop 22).take 8 = ["עד", "כותי", "פסול", "חוץ", "מגיטי", "נשים", "ושחרורי", "עבדים"] ∧
     (words.drop 30).take 2 = ["וכל", "השטרות"]) ∧
    ((shared false).Nodup ∧ (shared false).length = 3 ∧ retraction ∉ shared false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem four (i : Issue) :
    (inPassage «rabbi-meir» = true ∧
     (context9bp1.drop 9).take 6 = ["כשירין", "חוץ", "מגיטי", "נשים", "ושחרורי", "עבדים"] ∧
     (context9bp1.drop 27).take 4 = ["רצה", "לחזור", "בשניהם", "יחזור"] ∧
     (words.drop 0).take 6 = ["אחד", "גיטי", "נשים", "ואחד", "שיחרורי", "עבדים:"] ∧
     (words.drop 8).take 2 = ["בשלשה", "דרכים"]) ∧
    ((shared true).length = 4 ∧ (i ∈ shared true ∧ i ∉ shared false ↔ i = retraction)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ThreeParallelsAndTheFourth
