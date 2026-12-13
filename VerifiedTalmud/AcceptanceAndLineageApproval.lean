import VerifiedTalmud.Catalog
/-! 4:1:11. The report leaves open which scholar holds each view. Both positions accept, including the one that goes further and certifies eligibility. Interchanging the two possible assignments preserves acceptance but reverses approval. This prevents us from assigning a ruling to Rabbi Yehoshua ben Levi on that evidence. -/
namespace Talmud.AcceptanceAndLineageApproval
open Catalog

def words : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "אָמַר", "שְׁמוּעָתָא.", "רִבִּי", "חֲנִינָה", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "חַד", "מַכְשִׁיר", "וְחַד", "מְקַבֵּל.", "מָאן", "דְּמַכְשִׁיר", "מְקַבֵּל", "וּמָאן", "דְּמְקַבֵּל", "לֹא", "מַכְשִׁיר.", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן", "בְשֵׁם", "רַב", "נַחְמָן.", "בָּבֶל", "לְיוּחֲסִין", "עַד", "נָהָר", "יזק.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "אָמַר.", "רַב", "וּשְׁמוּאֵל.", "חַד", "אָמַר", "עַד", "נָהָר", "יזק.", "וְחַד", "אָמַר.", "עַד", "נָהָריואנִי.", "אָמַר", "רַב", "יְהוּדָה.", "בֵּין", "הַנְּהָרוֹת", "כְּגוֹלָה", "לְיוּחֲסִין.", "רִבִּי", "חֲנִינָה", "בֶּן", "בְּרוֹקָה", "בְשֵׁם", "רַב", "יְהוּדָה.", "בְּנֵי", "מֵישָׁא", "לֹא", "חָשׁוּ", "לָהֶם", "אֶלָּא", "מִשּׁוּם", "סָפֵק", "חֲלָלוֹת.", "כֹּהֲנִים", "שֶׁשָּׁם", "לֹא", "הִקְפִּידוּ", "עַל", "הַגְּרוּשׁוֹת.", "תַּמָּן", "אָמְרִין.", "מֵישָׁא", "מֵתָה", "מָדַיי", "חוֹלָה.", "עֵילָם", "וגבביי", "גוֹסְסוֹת.", "חֲבִיל", "יָמָא", "תְכִילְתָא", "דְבָבֵל.", "שנייא", "וגבביא", "וצררייא", "תְכִילְתָא", "דַחֲבִיל", "יָמָא."]

def accepts (_certifies : Bool) := true
def approves (certifies : Bool) := certifies

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 8).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 6).take 10 = ["רִבִּי", "חֲנִינָה", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "חַד", "מַכְשִׁיר", "וְחַד", "מְקַבֵּל."] ∧
     (words.drop 16).take 7 = ["מָאן", "דְּמַכְשִׁיר", "מְקַבֵּל", "וּמָאן", "דְּמְקַבֵּל", "לֹא", "מַכְשִׁיר."]) ∧
    ((approves c = true → accepts c = true) ∧ accepts (!c) = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 16).take 7 = ["מָאן", "דְּמַכְשִׁיר", "מְקַבֵּל", "וּמָאן", "דְּמְקַבֵּל", "לֹא", "מַכְשִׁיר."]) ∧
    (accepts c = accepts (!c) ∧ approves c ≠ approves (!c)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AcceptanceAndLineageApproval
