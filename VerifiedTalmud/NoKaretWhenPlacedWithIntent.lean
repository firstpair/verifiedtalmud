import VerifiedTalmud.Catalog
/-! 27a:11–13. He explains the mishna of one who intended to eat beyond the time but placed the blood improperly; placement not in its place is not like its place, so there is no karet. The flags mark intent beyond the time and misplaced blood. If he placed the blood improperly with intent that would otherwise make it piggul, it is disqualified without karet; proper placement with that intent would bring karet. -/
namespace Talmud.NoKaretWhenPlacedWithIntent
open Catalog

def paragraph11 : List String := ["תנן", "פסול", "ואין", "בו", "כרת", "בשלמא", "לריש", "לקיש", "היינו", "דקתני", "פסול", "ואין", "בו", "כרת"]
def paragraph12 : List String := ["אלא", "לרבי", "יוחנן", "מאי", "אין", "בו", "כרת", "קשיא"]
def paragraph13 : List String := ["ולשמואל", "מאי", "אין", "בו", "כרת", "ה\"ק", "אם", "נתן", "במחשבה", "פסול", "ואין", "בו", "כרת"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev karetFor (timeIntent misplaced : Bool) : Bool := timeIntent && !misplaced

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 2 = ["לריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 2 = ["לרבי", "יוחנן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 1 = ["ולשמואל"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 6 = ["היינו", "דקתני", "פסול", "ואין", "בו", "כרת"]) ∧
    (karetFor t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 28).take 7 = ["אם", "נתן", "במחשבה", "פסול", "ואין", "בו", "כרת"]) ∧
    (karetFor true false = true ∧ karetFor false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.NoKaretWhenPlacedWithIntent
