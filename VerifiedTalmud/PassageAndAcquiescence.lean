import VerifiedTalmud.Catalog
/-! 2:3:2. An observation that one rabbi did not protest is tested against a claim about the wider group. The second witness is hypothetical. -/
namespace Talmud.PassageAndAcquiescence
open Catalog

def words : List String := ["הלכה:", "לֹא", "יִפְתַּח", "אָדָם", "כול׳.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "פָנִי", "חַד", "חֲלִיטָר", "מִן", "אִיסטֹיב", "לְאִיסטֹיב.", "רִבִּי", "אֶבְדּוּמִי", "אֲחִי", "רִבִּי", "יוֹסֵי", "הֲוָה", "חַד", "חֲלִיטָר", "שָׁרִי", "תַחְותּוֹהִי.", "עָבַר", "רִבִּי", "אָחָא", "וְלֹא", "מָחָא.", "אָמַר.", "רַבָּנִן", "עָבְרִין", "וְלָא", "מַחְוֵי.", "כָּעַס", "עֲלוֹי", "רִבִּי", "אָחָא.", "אִיבְאַשׁ", "רִבִּי", "אֶבְדּוּמִי", "אֲחִי", "רִבִּי", "יוֹסֵה", "אִיבְאַשׁ.", "סְלִיק", "רְבִּי", "יוֹסֵי", "מְבַקֵּרְתֵיהּ.", "אָמַר.", "אֵיזִיל", "וְאִיבְּעִי", "מִינֵּיהּ.", "אֲזַל", "וָמַר", "בֵּי", "דִינָא", "וְרַחֵם", "עֲלוֹי", "בֵי", "דִינָא", "וַעֲתַר", "לֵיהּ", "תַּכְרִיכִין."]

def unanimousSilence (first second : Bool) := first && second

def inPassage (p : Person) : Bool :=
  if p = «rebbi-eudaimon-the-brother-of-rebbi-yose» then decide ((words.drop 15).take 5 = ["רִבִּי", "אֶבְדּוּמִי", "אֲחִי", "רִבִּי", "יוֹסֵי"]) else
  false

theorem oneWitness  :
    (inPassage «rebbi-eudaimon-the-brother-of-rebbi-yose» = true ∧
     (words.drop 25).take 5 = ["עָבַר", "רִבִּי", "אָחָא", "וְלֹא", "מָחָא."] ∧
     (words.drop 31).take 4 = ["רַבָּנִן", "עָבְרִין", "וְלָא", "מַחְוֵי."]) ∧
    (unanimousSilence true true ≠ unanimousSilence true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem missing (s : Bool) :
    (inPassage «rebbi-eudaimon-the-brother-of-rebbi-yose» = true ∧
     (words.drop 31).take 4 = ["רַבָּנִן", "עָבְרִין", "וְלָא", "מַחְוֵי."] ∧
     (words.drop 35).take 4 = ["כָּעַס", "עֲלוֹי", "רִבִּי", "אָחָא."]) ∧
    (unanimousSilence true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PassageAndAcquiescence
