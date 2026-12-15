import VerifiedTalmud.Catalog
/-! 2:2:5. The pair records Menasheh and the teacher before whom he sat. The setting identifies a Talmudic Menasheh. The speaker says he did not concentrate. The model links the request to inattention without assigning the pronouns beyond what the sentence establishes. -/
namespace Talmud.MenashehDozesBeforeZeira
open Catalog

def words : List String := ["מְנַשְּׁה", "הֲוָה", "יְתִיב", "קוֹמֵי", "רִבִּי", "זְעוּרָה", "וְאִינַמְנַם.", "אֲמַר", "לֵיהּ.", "חֲזוֹר", "לָךְ", "דְּלָא", "כָוְונִית."]

abbrev seatedBefore : Person × Person := («menasheh-(amora)»,«rav-zera»)
abbrev request (attentive : Bool) := !attentive

def inPassage (p : Person) : Bool :=
  if p = «menasheh-(amora)» then decide ((words.drop 0).take 1 = ["מְנַשְּׁה"]) else
  if p = «rav-zera» then decide ((words.drop 4).take 2 = ["רִבִּי", "זְעוּרָה"]) else
  false

theorem textualCase  :
    (inPassage «menasheh-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 0).take 7 = ["מְנַשְּׁה", "הֲוָה", "יְתִיב", "קוֹמֵי", "רִבִּי", "זְעוּרָה", "וְאִינַמְנַם."]) ∧
    (seatedBefore.1 = «menasheh-(amora)» ∧ seatedBefore.2 = «rav-zera») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «menasheh-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 9).take 4 = ["חֲזוֹר", "לָךְ", "דְּלָא", "כָוְונִית."]) ∧
    (request false = true ∧ request true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MenashehDozesBeforeZeira
