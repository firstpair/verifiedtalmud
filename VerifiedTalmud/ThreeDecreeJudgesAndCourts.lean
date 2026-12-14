import VerifiedTalmud.Catalog
/-! 105a:5–6. Admon, Ḥanan and Naḥum make three. Rav Pappa attributes Naḥum to Rabbi Natan, who adds Naḥum the Mede to the two of the first list, though the Sages did not agree. Ḥanan is left unnamed: the catalog has no entry settled for him. Rabbi Oshaya, cited by Rabbi Pineḥas, counts 394 courts, with as many synagogues, study halls and schools: four kinds of 394 each. Rabbi Pineḥas is left unnamed, as the catalog has several Amoraim of that name. -/
namespace Talmud.ThreeDecreeJudgesAndCourts
open Catalog

def paragraph5 : List String := ["ורמינהי", "שלשה", "דייני", "גזירות", "היו", "בירושלים", "אדמון", "וחנן", "ונחום", "א\"ר", "פפא", "מאן", "תנא", "נחום", "ר'", "נתן", "היא", "דתניא", "רבי", "נתן", "אומר", "אף", "נחום", "המדי", "מגוזרי", "גזירות", "שבירושלים", "היה", "ולא", "הודו", "לו", "חכמים"]
def paragraph6 : List String := ["ותו", "ליכא", "והאמר", "ר'", "פנחס", "אמר", "רבי", "אושעיא", "שלש", "מאות", "ותשעים", "וארבעה", "בתי", "דינין", "היו", "בירושלים", "כנגדן", "בתי", "כנסיות", "וכנגדן", "בתי", "מדרשות", "וכנגדן", "בתי", "סופרים", "דיינין", "טובא", "הוו", "וכי", "קאמרינן", "אגוזרי", "גזירות", "קאמרינן"]

def words : List String := paragraph5 ++ paragraph6
abbrev judges (named added : Nat) : Nat := named + added
abbrev institutions (courts kinds : Nat) : Nat := courts * kinds

def inPassage (p : Person) : Bool :=
  if p = «admon» then decide ((words.drop 6).take 1 = ["אדמון"]) else
  if p = «nahum-hamedi» then decide ((words.drop 22).take 2 = ["נחום", "המדי"]) else
  if p = «rav-pappa» then decide ((words.drop 10).take 1 = ["פפא"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 18).take 3 = ["רבי", "נתן", "אומר"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 38).take 2 = ["רבי", "אושעיא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «admon» = true ∧
     inPassage «nahum-hamedi» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 6).take 3 = ["אדמון", "וחנן", "ונחום"]) ∧
    (judges 2 1 = 3 ∧ judges a b = b + a) := by
  refine ⟨by decide, ?_⟩
  unfold judges
  omega

theorem consequence (c : Nat) :
    (inPassage «admon» = true ∧
     inPassage «nahum-hamedi» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 40).take 8 = ["שלש", "מאות", "ותשעים", "וארבעה", "בתי", "דינין", "היו", "בירושלים"]) ∧
    (institutions 394 4 = 1576 ∧ institutions c 1 = c) := by
  refine ⟨by decide, ?_⟩
  unfold institutions
  omega

end Talmud.ThreeDecreeJudgesAndCourts
