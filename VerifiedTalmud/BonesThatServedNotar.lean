import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 125a:9–10. The first clause, about a corpse’s thigh bone, has no olive-bulk of marrow, so the bone imparts impurity by contact but not by a tent; the latter clauses have an olive-bulk. The flags mark an olive-bulk and a corpse’s bone. Mari bar Avuh (Rav Mari bar Avuh; the Hebrew omits the title) said in Rabbi Yitzḥak’s name that bones of sacrificial animals that served as a base for notar render the hands impure. The flags mark a sacrificial bone and its serving notar. -/
namespace Talmud.BonesThatServedNotar
open Catalog

def paragraph9 : List String := ["הא", "לא", "קשיא", "רישא", "דליכא", "כזית", "סיפא", "דאיכא", "כזית", "ומאי", "קמ\"ל", "מילי", "מילי", "קא", "משמע", "לן"]
def paragraph10 : List String := ["רישא", "קמ\"ל", "דמוח", "מבפנים", "אינו", "מעלה", "ארוכה", "מבחוץ", "מוקדשין", "מאי", "קמ\"ל", "שימוש", "נותר", "מילתא", "היא", "דאמר", "מרי", "בר", "אבוה", "אמר", "רבי", "יצחק", "עצמות", "קדשים", "ששימשו", "נותר", "מטמאין", "את", "הידים", "הואיל", "ונעשה", "בסיס", "לדבר", "האסור"]

def words : List String := paragraph9 ++ paragraph10
abbrev tentImpurity (oliveBulk corpseBone : Bool) : Bool := corpseBone && oliveBulk
abbrev defilesHands (sacredBone servedNotar : Bool) : Bool := sacredBone && servedNotar

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-avuh» then decide ((words.drop 32).take 3 = ["מרי", "בר", "אבוה"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 35).take 3 = ["אמר", "רבי", "יצחק"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-mari-b-avuh» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 3).take 6 = ["רישא", "דליכא", "כזית", "סיפא", "דאיכא", "כזית"]) ∧
    (tentImpurity false c = false ∧ tentImpurity true true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-mari-b-avuh» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 38).take 7 = ["עצמות", "קדשים", "ששימשו", "נותר", "מטמאין", "את", "הידים"]) ∧
    (defilesHands true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.BonesThatServedNotar
