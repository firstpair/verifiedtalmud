import VerifiedTalmud.Catalog
/-! 4b:15. For a combined claim with land disputed, the oath occasioned by movable goods can extend to land. Take the qualifying oath as given and ignore other possible grounds. Compare the central treatment in Shevuot with the incidental one in Kiddushin. Their roles differ even when the conditions for extension agree. -/
namespace Talmud.ThePrincipalTeachingAboutExtension
open Catalog

def words : List String := ["הכא", "עיקר", "התם", "אגב", "גררא", "נסבה"]

def context4bp11 : List String := ["מתיב", "מר", "זוטרא", "בריה", "דרב", "נחמן", "טענו", "כלים", "וקרקעות", "הודה", "בכלים", "וכפר", "בקרקעות", "הודה", "בקרקעות", "וכפר", "בכלים", "פטור", "הודה", "מקצת", "קרקעות", "פטור", "מקצת", "כלים", "חייב"]
def context4bp13 : List String := ["לא", "לעולם", "אימא", "לך", "כלים", "וכלים", "נמי", "פטור", "והא", "דקתני", "כלים", "וקרקעות", "הא", "קמ\"ל", "הודה", "במקצת", "כלים", "חייב", "אף", "על", "הקרקעות"]
def context4bp14 : List String := ["מאי", "קמ\"ל", "זוקקין", "תנינא", "זוקקין", "הנכסים", "שאין", "להן", "אחריות", "את", "הנכסים", "שיש", "להן", "אחריות", "לישבע", "עליהם"]
inductive Venue where
  | oaths | acquisitions
  deriving DecidableEq
def primary (v : Venue) := v == .oaths
def includesLand (_venue : Venue) (movableOath land : Bool) := movableOath && land
def inPassage (p : Person) : Bool :=
  if p = «mar-zutra-b-rav-nachman» then decide ((context4bp11.drop 1).take 5 = ["מר", "זוטרא", "בריה", "דרב", "נחמן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «mar-zutra-b-rav-nachman» = true ∧
     (words.drop 0).take 2 = ["הכא", "עיקר"]) ∧
    (((context4bp13.drop 14).take 7 = ["הודה", "במקצת", "כלים", "חייב", "אף", "על", "הקרקעות"] ∧ (context4bp14.drop 4).take 12 = ["זוקקין", "הנכסים", "שאין", "להן", "אחריות", "את", "הנכסים", "שיש", "להן", "אחריות", "לישבע", "עליהם"]) ∧ (primary .oaths = true ∧ includesLand .oaths m true = m)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m l : Bool) :
    (inPassage «mar-zutra-b-rav-nachman» = true ∧
     (words.drop 2).take 4 = ["התם", "אגב", "גררא", "נסבה"]) ∧
    (((context4bp13.drop 14).take 7 = ["הודה", "במקצת", "כלים", "חייב", "אף", "על", "הקרקעות"] ∧ (context4bp14.drop 4).take 12 = ["זוקקין", "הנכסים", "שאין", "להן", "אחריות", "את", "הנכסים", "שיש", "להן", "אחריות", "לישבע", "עליהם"]) ∧ (primary .oaths ≠ primary .acquisitions ∧ includesLand .oaths m l = includesLand .acquisitions m l)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> cases l <;> decide

end Talmud.ThePrincipalTeachingAboutExtension
