import VerifiedTalmud.Catalog
/-! 84b:19. Rebbi calls the first person Father. The preceding narrative and the continuation on 85a identify him as Rabban Shimon ben Gamliel. Only one designation appears here. Count one entry per example even if its designation refers to a group. The current page supplies the first of three. -/
namespace Talmud.TheFirstEntryInRebbisListOfThree
open Catalog

def words : List String := ["והיינו", "דאמר", "רבי", "שלשה", "ענוותנין", "הן", "ואלו", "הן", "אבא"]

abbrev listed110 := words.drop 8
abbrev announced110 : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 1 = ["רבי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 8).take 1 = ["אבא"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 6 = ["והיינו", "דאמר", "רבי", "שלשה", "ענוותנין", "הן"] ∧
     (words.drop 6).take 3 = ["ואלו", "הן", "אבא"]) ∧
    (listed110.length = 1 ∧ announced110 - listed110.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 3).take 3 = ["שלשה", "ענוותנין", "הן"] ∧
     (words.drop 6).take 3 = ["ואלו", "הן", "אבא"]) ∧
    (1 + n = announced110 ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold announced110
  omega

end Talmud.TheFirstEntryInRebbisListOfThree
