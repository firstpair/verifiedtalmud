import VerifiedTalmud.Catalog
/-! 88b:9. In Shmuel’s distinction reported by Rav Naḥman, court denotes the Jewish court. Under otherwise lawful compulsion the two actors agree about disqualification for priestly marriage but differ on validity. The final explanation uses the likelihood of confusion after rejecting the earlier account. Among these four cases only unlawful compulsion by the outside authority carries neither consequence. -/
namespace Talmud.ConfusionOverCoercedDocuments
open Catalog

def words : List String := ["וטעמא", "מאי", "כדין", "בכדין", "דישראל", "מיחלף", "שלא", "כדין", "בכדין", "ישראל", "לא", "מיחלף:"]
def context88bp3 : List String := ["גמ׳", "אמר", "ר\"נ", "אמר", "שמואל", "גט", "המעושה", "בישראל", "כדין", "כשר", "שלא", "כדין", "פסול", "ופוסל"]
def context88bp4 : List String := ["ובעובדי", "כוכבים", "כדין", "פסול", "ופוסל", "שלא", "כדין", "אפי'", "ריח", "הגט", "אין", "בו"]
def context88bp8 : List String := ["אלא", "הא", "דרב", "משרשיא", "בדותא", "היא"]


def usable (court lawful : Bool) := court && lawful
def barsPriest (court lawful : Bool) := court || lawful

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context88bp3.drop 3).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context88bp3.drop 1).take 2 = ["אמר", "ר\"נ"]) else
  false

theorem differentEffects (l : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (context88bp4.drop 2).take 5 = ["כדין", "פסול", "ופוסל", "שלא", "כדין"] ∧
     (words.drop 2).take 4 = ["כדין", "בכדין", "דישראל", "מיחלף"]) ∧
    ((barsPriest true l = barsPriest false l ∧ usable true l ≠ usable false l) ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem neitherEffect (c l : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (context88bp4.drop 2).take 5 = ["כדין", "פסול", "ופוסל", "שלא", "כדין"] ∧
     (context88bp8.drop 1).take 5 = ["הא", "דרב", "משרשיא", "בדותא", "היא"] ∧
     (words.drop 6).take 6 = ["שלא", "כדין", "בכדין", "ישראל", "לא", "מיחלף:"]) ∧
    ((usable c l = false ∧ barsPriest c l = false) ↔ c = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> decide

end Talmud.ConfusionOverCoercedDocuments
