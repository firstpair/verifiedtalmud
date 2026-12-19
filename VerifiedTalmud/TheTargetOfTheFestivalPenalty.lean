import VerifiedTalmud.Catalog
/-! 13a:3. Compare a penalty on the person planning work for the festival with one attached to property. In the question the worker has died and the estate remains. The answer draws on Rabbi Yosei bar Ḥanina’s report allowing the son to sow the improved field after the Sabbatical Year. Use the continued existence of the field to test the two readings. -/
namespace Talmud.TheTargetOfTheFestivalPenalty
open Catalog

def words : List String := ["הכא", "מאי", "גברא", "קניס", "רבנן", "והא", "ליתיה", "או", "דלמא", "ממונא", "קניס", "רבנן", "והא", "איתיה"]

def context13ap4 : List String := ["א\"ל", "תניתוה", "שדה", "שנתקווצה", "בשביעית", "תזרע", "למוצאי", "שביעית", "נטייבה", "או", "נדיירה", "לא", "תזרע", "למוצאי", "שביעית", "ואמר", "ר'", "יוסי", "בר", "חנינא", "נקטינן", "הטיבה", "ומת", "בנו", "זורעה", "אלמא", "לדידיה", "קנסו", "רבנן", "לבריה", "לא", "קנסו", "רבנן", "ה\"נ", "לדידיה", "קנסו", "רבנן", "לבריה", "לא", "קנסו", "רבנן"]
def reaches (onProperty alive propertyRemains : Bool) :=
  if onProperty then propertyRemains else alive
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((context13ap4.drop 16).take 4 = ["ר'", "יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (alive property : Bool) :
    ((words.drop 2).take 12 = ["גברא", "קניס", "רבנן", "והא", "ליתיה", "או", "דלמא", "ממונא", "קניס", "רבנן", "והא", "איתיה"]) ∧
    (reaches true alive property ≠ reaches false alive property ↔ alive ≠ property) := by
  refine ⟨by decide, ?_⟩
  cases alive <;> cases property <;> decide

theorem consequence (target : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 0).take 2 = ["הכא", "מאי"] ∧
     (words.drop 2).take 5 = ["גברא", "קניס", "רבנן", "והא", "ליתיה"]) ∧
    (((context13ap4.drop 21).take 4 = ["הטיבה", "ומת", "בנו", "זורעה"] ∧ (context13ap4.drop 33).take 8 = ["ה\"נ", "לדידיה", "קנסו", "רבנן", "לבריה", "לא", "קנסו", "רבנן"]) ∧ (reaches target false true = false ↔ target = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases target <;> decide

end Talmud.TheTargetOfTheFestivalPenalty
