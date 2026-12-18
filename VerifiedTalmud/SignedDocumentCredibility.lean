import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SignedDocumentCredibility
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 15:4:3.
MODELING: Separate Yose ben Abun's inference to truthfulness from the questioner's requirement of an oral attestation. Verified here means that attestation was supplied. No automatic remarriage rule is inferred. -/

def inference (p : Person) (knowsLimit : Prop) (truthful : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (knowsLimit → truthful)

def usable (truthful : Prop) (verified : Prop) := truthful ∧ verified

def attribution3 : List String := ["וְהַכְּתָב", "מוֹכִיחַ.", "וְלַּא", "מִפִּיהָ", "מַאֲמִינִין", "אוֹתָהּ.", "שֶׁאִילּוּ", "לֹא", "אָמְרָה.", "בְּפָנַיי", "נִכְתָּב", "וּבְפָנַיי", "נֶחְתָּם.", "אַף", "אַתְּ", "שֶׁמָּא", "מַתִּירָהּ", "לְהִינָּשֵׂא.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "כְּהַהִיא", "דְאָמַר", "רִבִּי", "בּוּן.", "אֵינוֹ", "חָשׁוּד", "לְקַלְקְלָהּ", "בִּידֵי", "שָׁמַיִם.", "בְּבֵית", "דִּין", "חָשׁוּד", "לְקַלְקְלָהּ.", "שֶׁמִּתּוֹךְ", "שֶׁהוּא", "יוֹדֵעַ", "שֶׁאִם", "בָּא", "(וְעֵידָיו", "עִמּוֹ)", "[וְעִרְעֵר", "עִרְעוּרוֹ]", "בָּטֵל", "אַף", "הוּא", "מַחְתִּמוֹ", "בְעֵדִים", "כְּשֵׁירִים.", "וְהָכָא", "מִתּוֹךְ", "שֶׁהִיא", "יוֹדַעַת", "שֶׁלֹּא", "עָשׂוּ", "בָהּ", "דְּבָרֶיהָ", "אֶצֶל", "חֲבֵירָתָהּ", "כְּלוּם", "אַף", "הִיא", "אוֹמֶרֶת", "אֱמֶת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abun-jerusalem» then decide ((attribution3.drop 24).take 3 = ["דְאָמַר", "רִבִּי", "בּוּן."]) else
  false

theorem attestationStillNeeded (knowsLimit : Prop) (truthful : Prop) (verified : Prop) : (participant «rabbi-abun-jerusalem» = true) ∧
    (inference «rebbi-yose-b-rebbu-abun» knowsLimit truthful → knowsLimit → (usable truthful verified ↔ verified)) := by
  refine ⟨by decide, ?_⟩
  unfold inference usable at *
  grind

theorem negativeEvidence (knowsLimit : Prop) (truthful : Prop) (verified : Prop) : (participant «rabbi-abun-jerusalem» = true) ∧
    (inference «rebbi-yose-b-rebbu-abun» knowsLimit truthful → verified → ¬usable truthful verified → ¬knowsLimit ∧ ¬truthful) := by
  refine ⟨by decide, ?_⟩
  unfold inference usable at *
  grind

end Talmud.SignedDocumentCredibility
