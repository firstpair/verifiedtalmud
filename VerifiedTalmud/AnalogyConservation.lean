import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AnalogyConservation
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 6:1:3.
MODELING: Use the restrictions transmitted by Yose son of Abun for verbal analogy. Treat confirmation and non-abrogation as necessary conditions alongside a received basis. Contrast personal construction of a fortiori reasoning. -/

def allowed (p : Person) (received : Prop) (confirms : Prop) (overturns : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ received ∧ confirms ∧ ¬overturns

def attribution3 : List String := ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "אָמַר", "בְּשֵׁם", "רִבִּי", "אַבָּא", "בַּר", "מָמָל.", "אִם", "בָּא", "אָדָם", "לְדִין", "אַחַר", "גְּזֵירָה", "שָׁוָה", "[מֵעַצְמוֹ]", "עוֹשֶׁה", "אֶת", "הַשֶּׁרֶץ", "מְטַמֵּא", "בָאֹהֶל.", "וְאֶת", "הַמֵּת", "מְטַמֵּא", "בְכָעֲדָשָׁה.", "דּוּ", "דָרַשׁ.", "בֶּגֶד", "עוֹר", "בֶּגֶד", "עוֹר", "לִגְזֵירָה", "שָׁוָה.", "כָּךְ", "אִם", "יִהְיֶה", "הַשֶּׁרֶץ", "בְּיָדוֹ", "שֶׁלְאָדָם", "אֲפִילוּ", "טוֹבֵל", "בְּמֵי", "שִׁילוֹחַ", "אוֹ", "בְמֵי", "בְרֵאשִׁית", "אֵין", "לוֹ", "טַהֲרָה", "עוֹלָמִית.", "הִשִׁלִיכוֹ", "מְיָּדוֹ", "מִיַּד", "הוּא", "טַהוֹר.", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "רִבִּי", "בָּא", "בַּר", "מָמָל.", "אָדָם", "דָּן", "גְּזֵירָה", "שָׁוָה", "לְקַיֵים", "תַּלְמוּדוֹ.", "וְאֵין", "אָדָם", "דָּן", "גְּזֵירָה", "שָׁוָה", "לְבַטֵּל", "תַּלְמוּדוֹ.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "רִבִּי", "בָּא", "בַּר", "מָמָל.", "אָדַם", "דָּן", "קַל", "וָחוֹמֶר", "לָעַצְמוֹ", "וְאֵין", "אָדַם", "דָּן", "גְּזֵירָה", "שָׁוָה", "לְעַצְמוֹ.", "לְפִיכָךְ", "מְשִׁיבִין", "מִקַּל", "וָחוֹמֶר", "וְאֵין", "מְשִׁיבִין", "מִגְּזֵירָה", "שָׁוָה."]

def participant (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((attribution3.drop 6).take 4 = ["רִבִּי", "אַבָּא", "בַּר", "מָמָל."]) else
  false

theorem conflictVeto (received : Prop) (confirms : Prop) (overturns : Prop) : (participant «rebbi-abba-b-rebbi-mamal» = true) ∧
    (received → confirms → (¬allowed «rebbi-yose-b-rebbu-abun» received confirms overturns ↔ overturns)) := by
  refine ⟨by decide, ?_⟩
  unfold allowed at *
  grind

theorem recoveringTheMissingTest (received : Prop) (confirms : Prop) (overturns : Prop) : (participant «rebbi-abba-b-rebbi-mamal» = true) ∧
    (confirms → ¬overturns → (¬allowed «rebbi-yose-b-rebbu-abun» received confirms overturns ↔ ¬received)) := by
  refine ⟨by decide, ?_⟩
  unfold allowed at *
  grind

end Talmud.AnalogyConservation
