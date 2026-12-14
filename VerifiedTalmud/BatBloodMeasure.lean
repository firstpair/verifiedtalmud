import VerifiedTalmud.Catalog
/-! 8:1:10–11. The measure is enough to paint one eye. A true flag marks milk of a pure animal. Milk of an impure animal takes the eye-paint measure instead. -/
namespace Talmud.BatBloodMeasure
open Catalog

def paragraph10 : List String := ["תַּנֵּי.", "דָּם", "כְּדֵי", "לִכְחוֹל", "עַיִן", "אַחַת.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן.", "בְּדַם", "עֲטַלֵּף", "שָׁנוּ."]
def paragraph11 : List String := ["חָלָב.", "הָדָא", "דְאַתְּ", "אָמַר.", "בַּחֲלַב", "בְּהֵמָה", "טְהוֹרָה.", "אֲבָל", "בַּחֲלַב", "בְּהֵמָה", "טָמֵאָה", "כְּדֵי", "לִכְחוֹל", "עַיִן", "אַחַת."]

def words : List String := paragraph10 ++ paragraph11
abbrev transmits (p : Person) : Option Person := if p = «rebbi-yose-b-rebbu-abun» then some «rabbi-yochanan-b-napacha» else none
abbrev swallow (pure : Bool) := pure

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 7).take 3 = ["יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 1 = ["יוֹחָנָן."]) else
  false

theorem textualCase  :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 3 = ["בְּדַם", "עֲטַלֵּף", "שָׁנוּ."]) ∧
    (transmits «rebbi-yose-b-rebbu-abun» = some «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 8 = ["אֲבָל", "בַּחֲלַב", "בְּהֵמָה", "טָמֵאָה", "כְּדֵי", "לִכְחוֹל", "עַיִן", "אַחַת."]) ∧
    (swallow p = false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BatBloodMeasure
