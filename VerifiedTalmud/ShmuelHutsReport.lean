import VerifiedTalmud.Catalog
/-! 8:8:4. Identify the two preceding prepositions. They distinguish the departure from the subsequent report. Compare the two material terms with both mentions of Shmuel’s father. -/
namespace Talmud.ShmuelHutsReport
open Catalog

def words : List String := ["שְׁמוּאֵל", "עֲרַק", "מִן", "אָבוֹי", "אֲזַל", "וְקָם", "לֵיהּ", "בֵּין", "תְּרֵין", "צְרִיפִין", "דְּמִיסְכֵּינִין", "שְׁמַע", "קָלְהוֹן", "אָמְרִין", "בְּהָדֵין", "אַרְגֶּנְטִין", "אֲנָן", "אָכְלִין", "יוֹמָא", "דֵין", "בְּאַרְגֶּנְטוֹרִין", "דֲּהָבָא", "בְּאַרְגֶּנְטוֹרִין", "כַּסְפָּא.", "עֲאַל", "וַאֲמַר", "קוֹמֵי", "אָבוֹי.", "אֲמַר", "לֵיהּ", "צְרִיכִין", "אָנוּ", "לְהַחֲזִיק", "טוֹבָה", "לָרַמָּאִין", "שֶׁבָּהֶם."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 3).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["שְׁמוּאֵל"]) else
  if p = «avuha-di-shmuel» then decide ((words.drop 3).take 1 = ["אָבוֹי"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «avuha-di-shmuel» = true ∧
     (words.drop 0).take 4 = ["שְׁמוּאֵל", "עֲרַק", "מִן", "אָבוֹי"] ∧
     (words.drop 24).take 4 = ["עֲאַל", "וַאֲמַר", "קוֹמֵי", "אָבוֹי."]) ∧
    (hits.map (fun i => letters (words.getD (i-1) "")) = ["מן","קומי"].map letters) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «avuha-di-shmuel» = true ∧
     (words.drop 20).take 4 = ["בְּאַרְגֶּנְטוֹרִין", "דֲּהָבָא", "בְּאַרְגֶּנְטוֹרִין", "כַּסְפָּא."]) ∧
    (hits.headD 0 < 21 ∧ 21 < 23 ∧ 23 < hits.reverse.headD 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelHutsReport
