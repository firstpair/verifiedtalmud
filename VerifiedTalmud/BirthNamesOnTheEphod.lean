import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 36b:3. Read each triplet as a birth name, a negation and a collective designation. The sequence illustrates spelling only. Compare the four examples as written, leaving the order of the stones aside. -/
namespace Talmud.BirthNamesOnTheEphod
open Catalog

def words : List String := ["ואלא", "מאי", "אני", "מקיים", "כתולדותם", "כשמותן", "שקרא", "להן", "אביהן", "ולא", "כשמות", "שקרא", "להן", "משה", "ראובן", "ולא", "ראובני", "שמעון", "ולא", "שמעוני", "דן", "ולא", "הדני", "גד", "ולא", "הגדי", "תיובתא", "דרב", "כהנא", "תיובתא"]

abbrev forms := (words.drop 14).take 12
abbrev originals := ["ראובן","שמעון","דן","גד"]
abbrev tribal := ["ראובני","שמעוני","הדני","הגדי"]

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 13).take 1 = ["משה"]) else
  if p = «reuben» then decide ((words.drop 14).take 1 = ["ראובן"]) else
  if p = «simeon» then decide ((words.drop 17).take 1 = ["שמעון"]) else
  if p = «dan» then decide ((words.drop 20).take 1 = ["דן"]) else
  if p = «gad» then decide ((words.drop 23).take 1 = ["גד"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((words.drop 27).take 2 = ["דרב", "כהנא"]) else
  false

theorem textualCase  :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «moses» = true ∧
     inPassage «reuben» = true ∧
     inPassage «simeon» = true ∧
     inPassage «dan» = true ∧
     inPassage «gad» = true ∧
     (words.drop 5).take 9 = ["כשמותן", "שקרא", "להן", "אביהן", "ולא", "כשמות", "שקרא", "להן", "משה"] ∧
     (words.drop 14).take 12 = ["ראובן", "ולא", "ראובני", "שמעון", "ולא", "שמעוני", "דן", "ולא", "הדני", "גד", "ולא", "הגדי"]) ∧
    (forms = (originals.zip tribal).flatMap (fun p => [p.1,"ולא",p.2]))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «moses» = true ∧
     inPassage «reuben» = true ∧
     inPassage «simeon» = true ∧
     inPassage «dan» = true ∧
     inPassage «gad» = true ∧
     (words.drop 14).take 12 = ["ראובן", "ולא", "ראובני", "שמעון", "ולא", "שמעוני", "דן", "ולא", "הדני", "גד", "ולא", "הגדי"]) ∧
    (originals.filter (fun n => tribal.contains n) = [])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirthNamesOnTheEphod
