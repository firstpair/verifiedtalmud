import VerifiedTalmud.Catalog
/-! 47a:12–13. Ulla says in the name of Rabbi Yoḥanan: one who ate forbidden fat, separated an offering, became an apostate and repented, his offering stays rejected. The flags mark apostasy and insanity. Rabbi Yirmeya says in the name of Rabbi Abbahu in the name of Rabbi Yoḥanan that the same holds for one who became insane and recovered. The chain has three links ending with Rabbi Yoḥanan. -/
namespace Talmud.RejectedOfferingAfterApostasyOrMadness
open Catalog

def paragraph12 : List String := ["אמר", "עולא", "א\"ר", "יוחנן", "אכל", "חלב", "והפריש", "קרבן", "והמיר", "דתו", "וחזר", "בו", "הואיל", "ונדחה", "ידחה"]
def paragraph13 : List String := ["איתמר", "נמי", "א\"ר", "ירמיה", "אמר", "ר'", "אבהו", "א\"ר", "יוחנן", "אכל", "חלב", "והפריש", "קרבן", "ונשתטה", "וחזר", "ונשתפה", "הואיל", "ונדחה", "ידחה"]

def words : List String := paragraph12 ++ paragraph13
abbrev staysRejected (apostate insane : Bool) : Bool := apostate || insane
abbrev chain : List Person := [«rabbi-yirmeyah», «rabbi-abahu», «rabbi-yochanan-b-napacha»]

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["אמר", "עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 17).take 2 = ["א\"ר", "ירמיה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 20).take 2 = ["ר'", "אבהו"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 4).take 11 = ["אכל", "חלב", "והפריש", "קרבן", "והמיר", "דתו", "וחזר", "בו", "הואיל", "ונדחה", "ידחה"]) ∧
    (staysRejected true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 24).take 10 = ["אכל", "חלב", "והפריש", "קרבן", "ונשתטה", "וחזר", "ונשתפה", "הואיל", "ונדחה", "ידחה"]) ∧
    (staysRejected a true = true ∧ chain.length = 3 ∧ chain.getLast? = some «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RejectedOfferingAfterApostasyOrMadness
