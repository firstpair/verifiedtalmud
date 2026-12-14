import VerifiedTalmud.Catalog
/-! 1:1:16. The flags mark the principal and the agent as members of the covenant. The chain also names Rabbi Aḥa and Rabbi Yasa, who are not linked. Rabbi Zeira answers Rabbi Yose, who thought a gentile could appoint an Israelite: the gentile appoints no agent at all. -/
namespace Talmud.AgentWithinTheCovenant
open Catalog

def words : List String := ["רִבִּי", "זְעִירָא", "רִבִּי", "אָחָא", "רִבִּי", "יָסָא", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "יַנַּאי", "אַתֶּם", "גַּם", "אַתֶּם", "לְרַבּוֹת", "שְׁלוּחֲכֶם.", "מָה", "אַתֶּם", "בְּנֵי", "בְרִית", "אַף", "שְׁלוּחֲכֶם", "בְּנֵי", "בְרִית.", "אַתֶּם", "עוֹשִׂין", "שָׁלִיחַ", "וְאֵין", "הַגּוֹי", "עוֹשֶׂה", "שָׁלִיחַ.", "רִבִּי", "יוֹסֵי", "סָבַר", "מֵימַר", "אֵין", "גּוֹי", "עוֹשֶׂה", "שָׁלִיחַ", "בְּגוֹי", "אַחֵר", "חֲבֵירוֹ", "הָא", "בְיִשְׂרָאֵל", "עוֹשֶׂה.", "אָמַר", "לֵיהּ", "רִבִּי", "זְעִירָא", "מִינֵיהּ", "וּמִינֵיהּ", "אַתֶּם", "עוֹשִׂין", "שָׁלִיחַ", "לֹא", "בְיִשְׂרָאֵל.", "וְדִכְוָותָהּ", "אֵין", "הַגּוֹי", "עוֹשֶׂה", "שָׁלִיחַ", "וַאֲפִילוּ", "בְיִשְׂרָאֵל.", "הָתִיב", "רִבִּי", "הוֹשַׁעְיָה", "וְהָא", "מַתְנִיתָא", "מְסַיְיעָא", "לְרִבִּי", "יוֹחָנָן.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "וּמָה", "אִם", "יִרְצֶה", "הַגּוֹי", "הַזֶּה", "שֶׁלֹּא", "יִתְרוֹם", "פֵּירוֹתָיו", "אֵינוֹ", "תוֹרֵם.", "הָא", "אִם", "רָצָה", "תוֹרֵם.", "רִבִּי", "אַבָּא", "אָמַר", "בְּמַאֲמִין", "עַל", "יָדָיו."]

abbrev agencyValid (principalInCovenant agentInCovenant : Bool) := principalInCovenant && agentInCovenant

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 4 = ["רִבִּי", "זְעִירָא", "רִבִּי", "אָחָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 5 = ["רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "יַנַּאי"]) else
  if p = «rabbi-yannai» then decide ((words.drop 8).take 3 = ["בְּשֵׁם", "רִבִּי", "יַנַּאי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 16).take 8 = ["מָה", "אַתֶּם", "בְּנֵי", "בְרִית", "אַף", "שְׁלוּחֲכֶם", "בְּנֵי", "בְרִית."]) ∧
    (agencyValid true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 56).take 7 = ["וְדִכְוָותָהּ", "אֵין", "הַגּוֹי", "עוֹשֶׂה", "שָׁלִיחַ", "וַאֲפִילוּ", "בְיִשְׂרָאֵל."]) ∧
    (agencyValid false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AgentWithinTheCovenant
