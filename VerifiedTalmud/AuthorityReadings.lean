import VerifiedTalmud.Catalog
/-! Jerusalem Maaser Sheni 1:1:19 and Ketubot 5:7:3.
SOURCE: the two different pointed Hebrew names and three English spans
in the archived translations before revision. MODEL: the lookup covers
only the exact words and punctuation below. Distinguish this transcription
check from a judgment about the text's transmission. -/
namespace Talmud.AuthorityReadings
open Catalog

def blankHe : List String := ["רִבִּי", "יוֹחָנָן"]
def kingsHe : List String := ["רִבִּי", "יוֹנָתָן"]
def studyHe : List String := ["רִבִּי", "יוֹנָתָן."]

def blankEn : List String := ["Rebbi","Joḥanan:"]
def kingsEn : List String := ["Rebbi","Joḥanan:"]
def studyEn : List String := ["Rebbi","Joḥanan:"]
def key : List String → Option Person
  | ["רִבִּי","יוֹחָנָן"] | ["Rebbi","Joḥanan:"] => some «rabbi-yochanan-b-napacha»
  | ["רִבִּי","יוֹנָתָן"] | ["רִבִּי","יוֹנָתָן."] => some «rabbi-yonatan»
  | _ => none

theorem coinPair : key blankHe=some «rabbi-yochanan-b-napacha» ∧ key kingsHe=some «rabbi-yonatan» ∧
    key blankHe ≠ key kingsHe ∧ blankEn=kingsEn := by decide

theorem rotation : key studyHe=some «rabbi-yonatan» ∧ key studyEn=some «rabbi-yochanan-b-napacha» ∧
    key studyHe=key kingsHe ∧ studyHe≠kingsHe := by decide

theorem agreement : key blankEn=key blankHe ∧ key kingsEn≠key kingsHe ∧
    key studyEn≠key studyHe := by decide

theorem ambiguous (lookup : List String → Person)
    (h : lookup blankEn=«rabbi-yochanan-b-napacha») : lookup kingsEn ≠ «rabbi-yonatan» ∧ lookup studyEn ≠ «rabbi-yonatan» := by
  have d : «rabbi-yochanan-b-napacha» ≠ «rabbi-yonatan» := by decide
  rw [← coinPair.2.2.2,show studyEn=blankEn from rfl,h]
  exact ⟨d,d⟩

def recover (authority : Bool → Person) :=
  key blankHe=some (authority false) ∧ key kingsHe=some (authority true) ∧
  key studyHe=some (authority true)

theorem withContext (a : Bool → Person) :
    recover a ↔ a false=«rabbi-yochanan-b-napacha» ∧ a true=«rabbi-yonatan» := by
  simp [recover,coinPair,rotation,eq_comm]

theorem feasible : recover (fun k => if k then «rabbi-yonatan» else «rabbi-yochanan-b-napacha») := by
  rw [withContext]
  simp

end Talmud.AuthorityReadings
