import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 42b:6–10. The first flag marks collection from orphans’ property, the second from consecrated property. One collecting from a minor’s property must swear, as Abaye the Elder taught: orphans, adult or minor, are paid only with an oath. One might think nobody colludes against the Temple; Shmuel teaches that an oath is still needed. Collection from the borrower himself needs neither. -/
namespace Talmud.OathCollectingFromOrphansAndTemple
open Catalog

def paragraph6 : List String := ["שמואל", "אמר", "לקטן", "ליפרע", "מנכסי", "קטן", "להקדש", "ליפרע", "מנכסי", "הקדש"]
def paragraph7 : List String := ["לקטן", "ליפרע", "מנכסי", "קטן", "תנינא", "מנכסי", "יתומים", "לא", "יפרע", "אלא", "בשבועה", "תרתי", "למה", "לי"]
def paragraph8 : List String := ["הא", "קמשמע", "לן", "כדאביי", "קשישא", "דתני", "אביי", "קשישא", "יתומין", "שאמרו", "גדולים", "ואין", "צריך", "לומר", "קטנים", "בין", "לשבועה", "בין", "לזיבורית"]
def paragraph9 : List String := ["להקדש", "ליפרע", "מנכסי", "הקדש", "תנינא", "מנכסים", "משועבדים", "לא", "יפרעו", "אלא", "בשבועה", "ומה", "לי", "משועבדים", "להדיוט", "ומה", "לי", "משועבדים", "לגבוה"]
def paragraph10 : List String := ["איצטריך", "סלקא", "דעתך", "אמינא", "הדיוט", "הוא", "דאדם", "עושה", "קנוניא", "על", "הדיוט", "אבל", "הקדש", "דאין", "אדם", "עושה", "קנוניא", "על", "הקדש", "קא", "משמע", "לן"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev needsOath (fromOrphans fromTemple : Bool) := fromOrphans || fromTemple

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["שמואל", "אמר"]) else
  if p = «abaye-the-elder» then decide ((words.drop 29).take 3 = ["דתני", "אביי", "קשישא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye-the-elder» = true ∧
     (words.drop 2).take 4 = ["לקטן", "ליפרע", "מנכסי", "קטן"]) ∧
    (needsOath true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (o : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye-the-elder» = true ∧
     (words.drop 73).take 11 = ["אבל", "הקדש", "דאין", "אדם", "עושה", "קנוניא", "על", "הקדש", "קא", "משמע", "לן"]) ∧
    (needsOath o true = true ∧ needsOath false false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.OathCollectingFromOrphansAndTemple
