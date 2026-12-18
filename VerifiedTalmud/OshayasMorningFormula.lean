import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.MorningBlessingIsaiah
/-! 11a:25–27. Test the two independent constraints on the form of a blessing before the Gemara asks about the morning formula. Rabbi Yaakov reports Rabbi Oshaya. Join the introduction here to Isaiah 45:7 at 11b:1, checking the order of both clauses without treating the excerpt as the whole blessing. -/
namespace Talmud.OshayasMorningFormula
open Catalog

def paragraph25 : List String := ["מקום", "שאמרו", "להאריך", "אינו", "רשאי", "לקצר", "לקצר", "אינו", "רשאי", "להאריך", "לחתום", "אינו", "רשאי", "שלא", "לחתום", "שלא", "לחתום", "אינו", "רשאי", "לחתום:"]
def paragraph26 : List String := ["גמ׳", "מאי", "מברך"]
def paragraph27 : List String := ["אמר", "ר'", "יעקב", "א\"ר", "אושעיא"]

def words : List String := paragraph25 ++ paragraph26 ++ paragraph27
abbrev form1486 (long close actualLong actualClose : Bool) := (long == actualLong) && (close == actualClose)
abbrev opening1486 := Talmud.MorningBlessingIsaiah.clauses542

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-berakhot-11a» then decide ((words.drop 24).take 2 = ["ר'", "יעקב"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 26).take 2 = ["א\"ר", "אושעיא"]) else
  false

theorem textualCase (l c a b : Bool) :
    (inPassage «rabbi-yaakov-berakhot-11a» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 0).take 10 = ["מקום", "שאמרו", "להאריך", "אינו", "רשאי", "לקצר", "לקצר", "אינו", "רשאי", "להאריך"] ∧
     (words.drop 10).take 10 = ["לחתום", "אינו", "רשאי", "שלא", "לחתום", "שלא", "לחתום", "אינו", "רשאי", "לחתום:"]) ∧
    (form1486 l c a b = false ↔ l ≠ a ∨ c ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases c <;> cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yaakov-berakhot-11a» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 20).take 3 = ["גמ׳", "מאי", "מברך"] ∧
     (words.drop 23).take 5 = ["אמר", "ר'", "יעקב", "א\"ר", "אושעיא"]) ∧
    (opening1486 = ["יוצר","אור","ובורא","חשך"] ∧ opening1486.take 2 ≠ opening1486.drop 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OshayasMorningFormula
