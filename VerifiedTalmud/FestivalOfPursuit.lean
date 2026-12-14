import VerifiedTalmud.Catalog
/-! 7:4:3. Rabbi Yoḥanan limits the mishna to the festival of pursuit, and the next speaker says what that is. Number the festivals after the marriage. Only the first two are distinguished. -/
namespace Talmud.FestivalOfPursuit
open Catalog

def words : List String := ["רִבִּי", "יוֹחָנָן", "אָמַר.", "בְּרֶגֶל", "רְדוּפִין", "שָׁנוּ.", "אֵי", "זֶהוּ", "רֶגֶל", "הָרְדוּפִין.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "זֶה", "רֶגֶל", "רִאשׁוֹן", "שֶׁאָבִיה", "רוֹדְפָהּ", "לְבֵית", "בַּעֲלָהּ."]

abbrev explains (p : Person) : Option Person := if p = «rebbi-yose-b-rebbu-abun» then some «rabbi-yochanan-b-napacha» else none
abbrev festivalNumber (pursued : Bool) : Nat := if pursued then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוֹחָנָן"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 12).take 3 = ["יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 3).take 3 = ["בְּרֶגֶל", "רְדוּפִין", "שָׁנוּ."]) ∧
    (explains «rebbi-yose-b-rebbu-abun» = some «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 15).take 7 = ["זֶה", "רֶגֶל", "רִאשׁוֹן", "שֶׁאָבִיה", "רוֹדְפָהּ", "לְבֵית", "בַּעֲלָהּ."]) ∧
    (festivalNumber p = 1 ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FestivalOfPursuit
