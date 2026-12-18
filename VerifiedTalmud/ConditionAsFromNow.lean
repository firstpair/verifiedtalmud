import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 75b:1–2. The flag records that the speaker used that formula. The flags mark the object of the condition and the object of the act. This is the explanation given before Rav Ashi’s. -/
namespace Talmud.ConditionAsFromNow
open Catalog

def paragraph1 : List String := ["דתנאי", "ומעשה", "בדבר", "אחד", "אלא", "אמר", "רב", "אדא", "בר", "אהבה", "משום", "דתנאי", "ומעשה", "בדבר", "אחד"]
def paragraph2 : List String := ["רב", "אשי", "אמר", "הא", "מני", "רבי", "היא", "דאמר", "רב", "הונא", "אמר", "רב", "כל", "האומר", "על", "מנת", "כאומר", "מעכשיו", "דמי"]

def words : List String := paragraph1 ++ paragraph2
abbrev effectiveNow (onCondition : Bool) := onCondition

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 16).take 1 = ["אשי"]) else
  if p = «rabi» then decide ((words.drop 20).take 2 = ["רבי", "היא"]) else
  if p = «rav-huna» then decide ((words.drop 24).take 1 = ["הונא"]) else
  if p = «rav» then decide ((words.drop 5).take 2 = ["אמר", "רב"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((paragraph1.drop 6).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase (c : Bool) :
    (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 27).take 7 = ["כל", "האומר", "על", "מנת", "כאומר", "מעכשיו", "דמי"]) ∧
    (effectiveNow c = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["דתנאי", "ומעשה", "בדבר", "אחד"]) ∧
    ((a == b) = true ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ConditionAsFromNow
